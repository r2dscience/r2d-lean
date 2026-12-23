"""Rebuild the Addendum 187 library, check examples and compare the proof audit."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
MODULES = ROOT / "R2D187"


def read(path):
    return path.read_text(encoding="utf-8")


def theorem_rows():
    """Locate explicit named theorems. Count generated declarations separately."""
    for path in sorted(MODULES.glob("*.lean")):
        ns = []
        for line, text in enumerate(read(path).splitlines(), start=1):
            if text.startswith("namespace "):
                ns.append(text.split()[1])
            elif ns and text == "end " + ns[-1]:
                ns.pop()
            match = re.match(r"^(?:@\[[^]]+\] )?theorem ([\w'.]+)", text)
            if match:
                yield path, ".".join([*ns, match[1]]), line


def normalized(report):
    """Compare reports independently of ordering within each axiom list."""
    def ordered(match):
        return "[" + ", ".join(sorted(match.group(1).split(", "))) + "]"

    return sorted(re.sub(r"\[([a-zA-Z., ]*)\]", ordered, line.rstrip())
                  for line in report.splitlines() if line.strip())


def check_sources():
    sources = {p: read(p) for p in MODULES.glob("*.lean")}
    imports = set(re.findall(r"^import (\S+)$", read(ROOT / "R2D187.lean"), re.M))
    if imports != {"R2D187." + p.stem for p in sources}:
        raise SystemExit("Root imports do not match the Lean sources.")
    index = read(ROOT / "Index.md")
    saved = read(ROOT / "audit.txt")
    audited = {line.split()[0] for line in saved.splitlines() if line}
    names = set()
    for path, name, line in theorem_rows():
        ref = f"R2D187/{path.name}#L{line}"
        if name not in audited or f"`{name}` | [{line}]({ref})" not in index:
            raise SystemExit(f"Missing theorem or index link for {name}.")
        names.add(name)
    for doc in ("README.md", "Theorems.md", "Index.md"):
        for label, path, number in re.findall(
                r"\[`([\w'.]+)`\]\((R2D187/\w+\.lean)#L(\d+)\)", read(ROOT / doc)):
            target = sources[ROOT / path].splitlines()[int(number) - 1]
            if not re.search(r"\b(?:theorem|def|structure|abbrev) (?:\w+\.)*" +
                             re.escape(label.split(".")[-1]) + r"\b", target):
                raise SystemExit(f"Incorrect link for {label} at {path} line {number}.")
    checks = len(re.findall(r"^example\b", read(ROOT / "Tests.lean"), re.M))
    inventory = len(sources), len(names), checks
    if inventory != (12, 135, 24):
        raise SystemExit(f"Unexpected inventory {inventory}.")
    return sources


def check_manifest():
    # Compare the distributed UTF-8 files using the repository's LF endings.
    for entry in read(ROOT / "SHA256SUMS").splitlines():
        digest, path = entry.split("  ", 1)
        data = (ROOT / path).read_bytes().replace(b"\r\n", b"\n")
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit("Checksum mismatch for " + path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    setup = parser.add_mutually_exclusive_group()
    setup.add_argument("--get-cache", action="store_true", help="fetch imported Mathlib modules")
    setup.add_argument("--packages", type=Path, help="local Lake package overrides")
    args = parser.parse_args()
    lake = ["lake"]
    if args.packages:
        lake.append("--packages=" + str(args.packages.resolve(strict=True)))

    def run(*cmd, capture=False):
        print("+ lake", *cmd, flush=True)
        return subprocess.run([*lake, *cmd], cwd=ROOT, check=True, text=True,
                              encoding="utf-8", stdout=subprocess.PIPE if capture else None).stdout

    sources = check_sources()
    check_manifest()
    if args.get_cache:
        modules = sorted({m for text in sources.values()
                          for m in re.findall(r"^import (Mathlib\.[\w.]+)$", text, re.M)})
        run("exe", "cache", "get", *modules)
    run("env", "lean", "--version")
    run("--wfail", "build", "R2D187")
    lean = ["env", "lean", "-DwarningAsError=true"]
    run(*lean, "Tests.lean")
    actual = run(*lean, "Audit.lean", capture=True)
    if normalized(actual) != normalized(read(ROOT / "audit.txt")):
        print(actual)
        raise SystemExit("Audit differs from the saved report.")
    print("\n".join(actual.rstrip().splitlines()[-4:]))
    print("PASS. 12 proof modules, 135 indexed theorems and 24 examples. Audit matches.")


if __name__ == "__main__":
    main()
