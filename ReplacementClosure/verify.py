"""Check recursive replacement, successive distinctions and the proof audit."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
PRIOR = {"FixedRead", "JointCapacity", "Exhaustion", "CarryCapacity"}


def normalized(report):
    """Allow for different declaration order and different standard axiom order."""
    def ordered(match):
        return "[" + ", ".join(sorted(match.group(1).split(", "))) + "]"

    return sorted(re.sub(r"\[([a-zA-Z., ]*)\]", ordered, line.rstrip())
                  for line in report.splitlines() if line.strip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    setup = parser.add_mutually_exclusive_group()
    setup.add_argument("--get-cache", action="store_true",
                       help="get the pinned Mathlib cache for the direct imports")
    setup.add_argument("--packages", type=Path, help="local Lake package overrides")
    args = parser.parse_args()
    lake = ["lake"]
    if args.packages:
        lake.append("--packages=" + str(args.packages.resolve(strict=True)))

    def run(*cmd, capture=False):
        print("+ lake", *cmd, flush=True)
        return subprocess.run([*lake, *cmd], cwd=ROOT, check=True, text=True,
                              encoding="utf-8", stdout=subprocess.PIPE if capture else None).stdout

    sources = {}
    for lib in ("R2DPartI", "R2DProofs"):
        imports = set(re.findall(r"^import (\S+)$", (ROOT / (lib + ".lean")).read_text(encoding="utf-8"), re.M))
        files = sorted((ROOT / lib).glob("*.lean"))
        if imports != {lib + "." + p.stem for p in files}:
            raise SystemExit(f"Source files differ from the root imports for {lib}.")
        sources.update({p: p.read_text(encoding="utf-8") for p in files})
    if args.get_cache:
        modules = sorted({m for text in sources.values()
                          for m in re.findall(r"^import (Mathlib\.[\w.]+)$", text, re.M)})
        if not modules:
            raise SystemExit("No direct Mathlib imports found.")
        run("exe", "cache", "get", *modules)
    run("env", "lean", "--version")
    run("--wfail", "build", "R2DPartI", "R2DProofs")
    lean = ["env", "lean", "-DwarningAsError=true"]
    run(*lean, "Tests.lean")
    actual = run(*lean, "Audit.lean", capture=True)
    if normalized(actual) != normalized((ROOT / "audit.txt").read_text(encoding="utf-8")):
        print(actual)
        raise SystemExit("Audit differs from the saved report.")
    audited = {line.split()[0] for line in actual.splitlines() if line}
    index = (ROOT / "Theorems.md").read_text(encoding="utf-8")
    additions = {p: s for p, s in sources.items()
                 if p.parent.name == "R2DProofs" and p.stem not in PRIOR}
    names = set()
    for path, source in additions.items():
        for match in re.finditer(r"^theorem\s+(\w+)", source, re.M):
            name = "R2D.Proofs." + path.stem + "." + match[1]
            line = source.count("\n", 0, match.start()) + 1
            ref = f"R2DProofs/{path.name}#L{line}"
            if name not in audited or f"`{name}` | [{line}]({ref})" not in index:
                raise SystemExit(f"Missing proof or index entry for {name}.")
            names.add(name)
    checks = len(re.findall(r"^example\b", (ROOT / "Tests.lean").read_text(encoding="utf-8"), re.M))
    inventory = len(additions), len(names), checks
    if inventory != (13, 142, 13):
        raise SystemExit(f"Unexpected module, declaration or test counts {inventory}.")
    print("\n".join(actual.rstrip().splitlines()[-5:]))
    print("PASS. 13 new modules, 142 indexed statements, 13 application checks. Audit matches.")


if __name__ == "__main__":
    main()
