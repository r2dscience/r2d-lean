"""Verify the Lean project on recovery and substitutions at the two horizons."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
RECOVERY = ('CountRecovery', 'HorizonRecovery', 'JointSupport', 'NoReference', 'PairedCarry', 'PersistentLoss', 'RecursivePairs', 'ReplacementChains', 'StableTarget', 'MultiplicityTest')
SUBSTITUTIONS = ('AdmittedCounts', 'BridgeObserver', 'CutInvariant', 'JointContinuations', 'OppositeLimits', 'OuterComparison', 'PairIntervals', 'ResponseProbe', 'ThreeLevels', 'RepeatedBoundary')
ADDED = set(RECOVERY + SUBSTITUTIONS)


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
    index = (ROOT / "Index.md").read_text(encoding="utf-8")
    additions = {p: s for p, s in sources.items()
                 if p.parent.name == "R2DProofs" and p.stem in ADDED}
    names = set()
    counts = {}
    for path, source in additions.items():
        namespaces = []
        counts[path.stem] = 0
        for line, text in enumerate(source.splitlines(), 1):
            if text.startswith("namespace "):
                namespaces.append(text.split()[1])
            if namespaces and text == "end " + namespaces[-1]:
                namespaces.pop()
            match = re.match(r"^(?:theorem|lemma)\s+(\w+)", text)
            if not match:
                continue
            name = ".".join([*namespaces, match[1]])
            ref = f"R2DProofs/{path.name}#L{line}"
            if name not in audited or f"`{name}` | [{line}]({ref})" not in index:
                raise SystemExit(f"Missing proof or index entry for {name}.")
            names.add(name)
            counts[path.stem] += 1
    if set(re.findall(r"^\| `([\w.]+)` \|", index, re.M)) != names:
        raise SystemExit("Index entries differ from source declarations.")
    guide = (ROOT / "Theorems.md").read_text(encoding="utf-8")
    for label, path, number in re.findall(r"\[`(\w+)`\]\((R2D\w+/\w+\.lean)#L(\d+)\)", guide):
        source = sources[ROOT / path].splitlines()[int(number) - 1]
        if not re.match(r"^(?:theorem|lemma)\s+" + re.escape(label) + r"\b", source):
            raise SystemExit(f"Incorrect link for {label} at {path} line {number}.")
    checks = len(re.findall(r"^example\b", (ROOT / "Tests.lean").read_text(encoding="utf-8"), re.M))
    inventory = (len(additions), len(names), sum(counts[m] for m in RECOVERY),
                 sum(counts[m] for m in SUBSTITUTIONS), checks)
    if inventory != (20, 215, 111, 104, 57):
        raise SystemExit(f"Unexpected inventory {inventory}.")
    print("\n".join(actual.rstrip().splitlines()[-5:]))
    print("PASS. 20 new modules, 215 indexed results (111 recovery, 104 substitutions), 57 checks. Audit matches.")


if __name__ == "__main__":
    main()
