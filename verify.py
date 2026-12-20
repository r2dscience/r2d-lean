"""Rebuild both proof projects, run all examples and check the dependency reports."""
from pathlib import Path
import argparse
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def run(folder, args, capture=False):
    print(f"[{folder.name}] {' '.join(args)}", flush=True)
    return subprocess.run(args, cwd=folder, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout

def verify(project, packages=None, get_cache=False):
    folder=ROOT/project
    lake=['lake']
    if packages:
        lake.append('--packages='+str(Path(packages).resolve(strict=True)))
    if get_cache:
        # Cache the union of direct Mathlib imports and their dependencies.
        modules = sorted({m for p in (folder/'R2DPartI').glob('*.lean')
                          for m in re.findall(r'^import (Mathlib\.[A-Za-z0-9_.]+)$',
                                              p.read_text(encoding='utf-8'), re.M)})
        if not modules:
            raise SystemExit('No Mathlib imports found in Part I.')
        run(folder, lake+['exe', 'cache', 'get', *modules])
    run(folder, lake+['--wfail','build'])
    lean=lake+['env','lean','-DwarningAsError=true']
    run(folder, lean+['Tests.lean'])
    actual=run(folder, lean+['Audit.lean'],capture=True)
    saved=(folder/'audit.txt').read_text(encoding='utf-8')
    # Lean can reorder the declarations or the standard axioms within a line.
    def normalized(t):
        def sort_axioms(m):
            return '['+', '.join(sorted(m.group(1).split(', ')))+']'
        return sorted(re.sub(r'\[([a-zA-Z., ]+)\]',sort_axioms,l.rstrip())
                      for l in t.splitlines() if l.strip())
    if normalized(actual)!=normalized(saved):
        print(actual)
        raise SystemExit(f"{project} audit differs from the reference report. Review before release.")
    sources=([folder/'R2D181.lean'] if project=='Addendum181'
             else list((folder/'R2DPartI').glob('*.lean')))
    n=sum(len(re.findall(r'^theorem\s+',p.read_text(encoding='utf-8'),re.M)) for p in sources)
    examples=len(re.findall(r'^example\b',(folder/'Tests.lean').read_text(encoding='utf-8'),re.M))
    print(f"{project} passed. {n} named theorems and {examples} examples. Audit matches.")
    return n, examples

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sources=parser.add_mutually_exclusive_group()
    sources.add_argument('--packages',help='Path to a local Lake package override for Part I')
    sources.add_argument('--get-cache',action='store_true',help='Fetch the pinned Mathlib cache for Part I')
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit('Run Python without optimization so that all checks execute.')
    a=verify('Addendum181')
    b=verify('PartI',args.packages,args.get_cache)
    if (a, b) != ((28, 10), (878, 88)):
        raise SystemExit(f"Source counts differ from the v0.1.0 inventory: {a=}, {b=}")
    for name in ('verify_171.py','verify_172.py','verify_carry.py','verify_occupancy.py','verify_six.py'):
        run(ROOT/'PartI',[sys.executable,'-B',name])
    print(f"PASS. {a[0]+b[0]} named theorems, {a[1]+b[1]} Lean examples and five separate Python checks.")

if __name__=='__main__':
    main()
