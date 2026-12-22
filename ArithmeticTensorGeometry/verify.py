"""Rebuild the standalone Addendum 182 project and run all finite checks."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(*args):
    print("+", " ".join(map(str, args)), flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later.")
    run("lake", "env", "lean", "--version")
    run("lake", "build")
    run("lake", "env", "lean", "Audit.lean")
    sources = sorted((ROOT / "R2DATG").glob("*.lean"))
    total = private = 0
    for path in sources:
        source = path.read_text(encoding="utf-8")
        public_here = len(re.findall(r"^theorem ", source, re.M))
        private_here = len(re.findall(r"^private theorem ", source, re.M))
        print(f"{path.name}: {public_here} public and {private_here} private theorems.")
        total += public_here
        private += private_here
    if (total, private) != (122, 20):
        raise SystemExit("Check the declaration inventory before changing the expected totals.")
    checks = sorted((ROOT / "checks").glob("*.py"))
    if len(checks) != 4:
        raise SystemExit("Expected the four independent check scripts.")
    for path in checks:
        run(sys.executable, str(path.relative_to(ROOT)))
    print("PASS. 122 public theorems, 20 private supporting theorems, four Python checks.")


if __name__ == "__main__":
    main()
