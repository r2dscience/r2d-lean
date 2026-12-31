#!/usr/bin/env python3
"""Rebuild with Lean 4.19.0 and audit every named theorem. Python standard library only."""
from pathlib import Path
import subprocess as sp, re, os, sys
os.chdir(Path(__file__).resolve().parent)
out=Path("verification")
out.mkdir(exist_ok=True)
def run(*args):
    p=sp.run(args,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    if p.returncode:
        print(p.stdout)
        sys.exit(p.returncode)
    return p.stdout

version=run('lean','--version')
if 'version 4.19.0,' not in version: raise RuntimeError('Use leanprover/lean4:v4.19.0')
print(version.strip(),flush=True)
build=run('lake','--wfail','build')
print(build,flush=True)
if 'warning:' in build or 'error:' in build: raise RuntimeError(build)
lines=['import R2D','']
idx=['# Lean theorem index', '', '[Real analysis and the exact threshold](Analysis/THEOREMS.md) · [Proof guide](PROOFS.md)', '', '## Finite project','','Each link points to a source declaration. The counts include supporting lemmas.','']
counts={}
names=[]
for file in sorted(Path('R2D').glob('*.lean')):
    i=file.stem
    txt=file.read_text()
    if re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*(opaque|axiom|constant)\s',txt,re.M):
        raise ValueError(file)
    log=run('lake','env','lean','-DwarningAsError=true',str(file))
    if log.strip(): raise RuntimeError(log)
    scope=[]
    here=[]
    for j,line in enumerate(txt.splitlines(),1):
        if line.startswith('namespace '): scope.append(line.split()[1])
        if line.startswith('end ') and scope and line.split()[1]==scope[-1]:scope.pop()
        m=re.match(r'^(?:@\[[^]]*\]\s+)?(?:theorem|lemma)\s+(\S+)',line)
        if m:
            name='.'.join(scope+[m.group(1)])
            names.append(name)
            lines.append('#print axioms '+name)
            here.append(f'- [{name}]({file}#L{j})')

    if not here: raise ValueError(i)
    counts[i]=len(here)
    idx.extend([f'## {i} · {len(here)} declarations','']+here+[''])
    print(i,len(here),flush=True)
Path('Audit.lean').write_text('\n'.join(lines)+'\n')
audit=run('lake','env','lean','-DwarningAsError=true','Audit.lean')
found=dict(re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",audit))
if len(names) != 64 or len(set(names)) != len(names) or sorted(found)!=sorted(names): raise RuntimeError(audit[:1200])
for name,deps in found.items():
    extra={x.strip() for x in deps.split(',')}-{'propext','Classical.choice','Quot.sound',''}
    if extra: raise RuntimeError((name,extra))
(out/'axioms.txt').write_text(audit)
Path('THEOREMS.md').write_text('\n'.join(idx))
summary=version+'Build and all individual warning-as-error checks passed.\n'
summary+=''.join(f'{i:16s}{c:3d}\n' for i,c in counts.items())
summary+=f'Total   {len(names)} named theorems and supporting lemmas.\n'
summary+='Every finite declaration passed #print axioms review. Only standard Lean logical axioms were allowed.\n'
summary+='Formal hypotheses are part of theorem statements. See PROOFS.md for scope.\n'
(out/'verification.txt').write_text(summary)
print(summary)
finite=run(sys.executable,'checks/record.py')
(out/'record.txt').write_text(finite)
print(finite)
