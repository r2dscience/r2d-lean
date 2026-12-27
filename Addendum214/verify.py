"""Verify the Lean project and the two finite tables in an empty build directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys
import shutil
import re
import hashlib

base = Path(__file__).resolve().parent
env = os.environ.copy()
for key in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT"):
    env.pop(key,None)

def run(here, *cmd):
    print("$", *cmd, flush=True)
    return subprocess.check_output(cmd, cwd=here, env=env, text=True)

def hashes():
    for line in (base/"SHA256SUMS").read_text().splitlines():
        digest,name=line.split("  ",1)
        if hashlib.sha256((base/name).read_bytes()).hexdigest()!=digest:
            raise ValueError("Hash mismatch for "+name)

def main():
    if (base/"SHA256SUMS").exists():
        hashes()
    with TemporaryDirectory(prefix="R2D214-") as work:
        d=Path(work)
        for file in ["Audit.lean","R2D214.lean","checks.py","lakefile.toml",
                     "lake-manifest.json","lean-toolchain"]:
            shutil.copyfile(base/file,d/file)
        shutil.copytree(base/"R2D214",d/"R2D214",ignore=shutil.ignore_patterns("*.olean","*.ilean"))
        log=run(d,"lean","--version")+run(d,"lake","--version")
        log+=run(d,"lake","--wfail","build","R2D214")
        report=run(d,"lake","env","lean","-DwarningAsError=true","Audit.lean")
        if 'PASS. 9 modules' not in report:
            raise ValueError("Missing module in axiom audit")
        theorem_count=0
        for mod in (d/"R2D214").glob("*.lean"):
            for n in re.findall(r"^(?:private )?theorem (\w+)",mod.read_text(),re.M):
                key="R2D214."+mod.stem+"  R2D214."+("Wholes." if mod.stem=="Wholes" else "")+n+"  "
                if key not in report:
                    raise ValueError("Missing theorem "+key)
                theorem_count+=1
        if theorem_count!=85:
            raise ValueError("Expected 85 named declarations.")
        log+="\n".join(report.splitlines()[-2:])+"\n"
        log+=f"All {theorem_count} explicit theorem declarations accounted for.\n"
        log+=run(d,sys.executable,"--version")
        log+=run(d,sys.executable,"checks.py")
        print(log,end="")
        for filename in ("Returns.csv","Profiles.csv"):
            if (base/"verification"/filename).read_bytes()!=(d/"verification"/filename).read_bytes():
                raise ValueError("Regenerated data differ for "+filename)
        if "--record" in sys.argv:
            (base/"verification"/"run.txt").write_text(log)
            (base/"verification"/"axioms.txt").write_text(report)
        print("Fresh Lean build, axiom audit, arithmetic checks and CSV comparison passed.")

if __name__=="__main__":
    main()
