#!/usr/bin/env python3
"""Compile all three modules, link the finite grid, and check axiom dependencies.
Run from Analysis with lake env python3 verify.py after building the finite project.
"""
import os, re, sys, subprocess
from pathlib import Path
d=Path(__file__).resolve().parent
os.chdir(d)
finite=d.parent / '.lake/build/lib/lean'
if not (finite/'R2D/Grid.olean').exists():
    sys.exit('Run bash verify.sh in the parent directory first.')
out=Path('verification')
out.mkdir(exist_ok=True)
oleans=d/'.lake/build/checked'
oleans.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_PATH']=os.pathsep.join([str(oleans), str(finite), os.environ.get('LEAN_PATH','')])
def run(*args):
    p=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        sys.exit(p.returncode)
    return p.stdout
version=run('lean','--version')
assert 'version 4.19.0,' in version
idx=['# Real analysis and exact grid theorem index','','[Proof guide](../PROOFS.md) · [Finite project](../THEOREMS.md)','']
names=[]
counts=[]
imports=[]
for m in ('Analytic','Profile','GridBridge'):
    f=Path(m+'.lean')
    text=f.read_text()
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*(opaque|axiom|constant)\s',text,re.M)
    msg=run('lean','-DwarningAsError=true','-o',str(oleans/(m+'.olean')),str(f))
    if msg.strip(): raise RuntimeError(msg)
    imports.append('import '+m)
    ns=re.search(r'^namespace (\S+)',text,re.M)[1]
    here=[]
    for n,line in enumerate(text.splitlines(),1):
        match=re.match(r'^(?:@\[[^]]*\]\s+)?(?:theorem|lemma)\s+(\S+)',line)
        if match:
            name=ns+'.'+match[1]
            names.append(name)
            here.append(f'- [{name}]({f}#L{n})')
    idx.extend([f'## {m} · {len(here)} declarations','']+here+[''])
    counts.append(f'{m:16s}{len(here):3d}')
    print(counts[-1],flush=True)
Path('Audit.lean').write_text('\n'.join(imports+['']+['#print axioms '+n for n in names])+'\n')
report=run('lean','-DwarningAsError=true','Audit.lean')
found=dict(re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",report))
if len(names)!=48 or len(set(names))!=len(names) or sorted(found)!=sorted(names):
    raise RuntimeError('Audit does not cover the published index')
for name,deps in found.items():
    excess={x.strip() for x in deps.split(',')}-{'propext','Quot.sound','Classical.choice',''}
    if excess: raise RuntimeError((name,excess))
(out/'axioms.txt').write_text(report)
Path('THEOREMS.md').write_text('\n'.join(idx))
summary=version+'Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b\n'
summary+='All three modules and their combined audit passed with -DwarningAsError=true.\n'
summary+='\n'.join(counts)+f'\nTotal   {len(names)} named theorems and supporting lemmas.\n'
summary+='Every declaration passed #print axioms review. Only standard Lean logical axioms were allowed.\n'
(out/'verification.txt').write_text(summary)
print(summary)
