"""Build the project, test the statements, and check every named theorem.
Run in the unpacked Addendum210 project with Python 3.10 or later.
The receipt in verification/ belongs to the author's build. This program
leaves it intact unless --record is passed and prints a new receipt to standard output.
"""
from pathlib import Path
import re
import subprocess
import sys
import json

P = Path(__file__).resolve().parent


def run(*command):
    result = subprocess.run(command, text=True, cwd=P, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout


def inventory():
    names = set()
    modules = sorted((P / "R2D210").glob("*.lean"))
    for src in modules:
        code = re.sub(r"\/-.*?-\/", "", src.read_text(encoding="utf-8"), flags=re.S)
        namespaces = re.findall(r"^namespace (\S+)", code, re.M)
        if len(namespaces) != 1:
            raise ValueError(f"Check namespace for {src}")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", code):
            raise ValueError(f"Check proof sources in {src}")
        for th in re.findall(r"^theorem (\S+)", code, re.M):
            name = f"{namespaces[0]}.{th}"
            if name in names:
                raise ValueError(f"Duplicate name {name}")
            names.add(name)
    imports = {f"import R2D210.{p.stem}" for p in modules}
    if imports != set((P / "R2D210.lean").read_text().splitlines()):
        raise ValueError("Mismatch between modules and aggregate import.")
    return names


def audit(lines):
    expected = inventory()
    found = set()
    axioms = set()
    for line in lines.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        if not match:
            raise ValueError(f"Unrecognized axiom report line {line!r}")
        name, deps = match.groups()
        if name in found:
            raise ValueError(f"Repeated name {name}")
        found.add(name)
        if deps:
            axioms.update(deps.split(", "))
    if expected != found:
        raise ValueError(f"Unmatched names {expected ^ found}")
    if axioms - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"Unexpected dependencies {axioms}")
    return (f"{len(found)} named theorem declarations audited.\n"
            f"Dependencies across the full audit: {', '.join(sorted(axioms))}.")


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    print(run("lean", "--version").strip(), flush=True)
    print(run("lake", "--wfail", "build", "R2D210").strip(), flush=True)
    packages = json.loads((P / "lake-manifest.json").read_text())["packages"]
    rev = next(dep["rev"] for dep in packages if dep["name"] == "mathlib")
    if run("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD").strip() != rev:
        raise ValueError("Wrong mathlib revision.")
    print(f"mathlib {rev}", flush=True)
    run("lake", "env", "lean", "-DwarningAsError=true", "Tests.lean")
    print("All regression examples passed.", flush=True)
    report = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    print(audit(report), flush=True)
    if "--record" in sys.argv:
        (P / "verification").mkdir(exist_ok=True)
        (P / "verification/axioms.txt").write_text(report, encoding="utf-8")
    for src in ("checks.py", "clock_checks.py", "crossing_checks.py"):
        print(run(sys.executable, src), flush=True)


if __name__ == "__main__":
    main()
