"""Check the unit, compatibility and geometric shrinking investigation."""
import argparse
from pathlib import Path
import subprocess
import re

root = Path(__file__).resolve().parent


def read(p):
    return p.read_text(encoding="utf-8")


def rows():
    for p in sorted((root / "Resolution").glob("*.lean")):
        namespaces = []
        for number, line in enumerate(read(p).splitlines(), start=1):
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            elif namespaces and line == "end " + namespaces[-1]:
                namespaces.pop()
            if line.startswith("theorem "):
                yield p, ".".join(namespaces + [line.split()[1]]), number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    setup = parser.add_mutually_exclusive_group()
    setup.add_argument("--packages", type=Path, help="Lake local package overrides")
    setup.add_argument("--get-cache", action="store_true", help="fetch imported Mathlib modules")
    args = parser.parse_args()
    lake = ["lake"]
    if args.packages:
        lake.append("--packages=" + str(args.packages.resolve(strict=True)))

    def run(*commands, capture=False):
        print("+ lake", *commands, flush=True)
        return subprocess.run(lake + list(commands), cwd=root, check=True,
                              stdout=subprocess.PIPE if capture else None,
                              encoding="utf-8").stdout

    if args.get_cache:
        imports = sorted({m for path in root.glob("*/*.lean") if path.parent.name != ".lake"
                          for m in re.findall(r"^import (Mathlib\.[\w.]+)$", read(path), re.M)})
        run("exe", "cache", "get", *imports)
    run("env", "lean", "--version")
    run("--wfail", "build", "Resolution")
    checks = ["env", "lean", "-DwarningAsError=true"]
    run(*checks, "Tests.lean")
    report = run(*checks, "Audit.lean", capture=True)
    if sorted(report.splitlines()) != sorted(read(root / "audit.txt").splitlines()):
        raise SystemExit("Unexpected audit output.\n" + report)
    index = read(root / "Index.md")
    names = set()
    for path, name, number in rows():
        if ("checked " + name) not in report.splitlines():
            raise SystemExit("Missing checked name " + name)
        if f"{name} | [{number}](Resolution/{path.name}#L{number})" not in index:
            raise SystemExit("Missing index entry " + name)
        names.add(name)
    imports = set(re.findall(r"^import Resolution\.(\w+)$", read(root / "Resolution.lean"), re.M))
    files = {p.stem for p in (root / "Resolution").glob("*.lean")}
    tests = len(re.findall(r"^example\b", read(root / "Tests.lean"), re.M))
    if files != imports or (len(files), len(names), tests) != (12, 130, 18):
        raise SystemExit("Unexpected inventory")
    for line in report.splitlines():
        if not line.startswith("checked "):
            print(line)
    print(f"PASS. {len(files)} new modules, {len(names)} explicit theorems, {tests} examples.")


if __name__ == "__main__":
    main()
