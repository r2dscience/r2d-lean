"""Build, audit dependencies and reproduce the integer certificates locally."""
from pathlib import Path
from collections import Counter
import re, sys, subprocess as sp, argparse, tempfile
root=Path(__file__).resolve().parent
lean=root
logs=root/'verification'
checks=root/'checks'
logs.mkdir(exist_ok=True)
def run(args, log=None, cwd=lean):
    print('Running',*args,flush=True)
    proc=sp.run(args,cwd=cwd,stdout=sp.PIPE,stderr=sp.STDOUT)
    if log: (logs/log).write_bytes(proc.stdout)
    if proc.returncode:
        print(proc.stdout.decode()[-3300:])
        proc.check_returncode()
    return proc.stdout
def declarations():
    for f in sorted((lean/'R2D').glob('*.lean')):
        stack=[]
        for no,l in enumerate(f.read_text().splitlines(),1):
            m=re.match(r'^(namespace|section|end|theorem) (\S+)',l)
            if not m: continue
            op, word=m.groups()
            if op=='theorem':
                name='.'.join([s for s in stack if s]+[word])
                yield name,f.relative_to(root),no
            elif op=='end':stack.pop()
            else:stack.append(word if op=='namespace' else '')
        assert not stack
def audit():
    for f in (lean/'R2D').glob('*.lean'):
        if re.search(r'\b(sorryAx|sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*(opaque|axiom|constant)\s',f.read_text(),re.M):
            raise RuntimeError('Check declaration in '+f.name)
    names=list(declarations())
    assert len(names)==len(set(n for n,_,_ in names))
    (logs/'index.tsv').write_text('Declaration\tSource\tLine\n'+''.join(
         f'{n}\t{f}\t{l}\n' for n,f,l in names))
    for task,directive in [('Audit','#print axioms'),('Statements','#check')]:
        (lean/(task+'.lean')).write_text('import R2D\n\n'+''.join(
           f'{directive} {n}\n' for n,f,l in names))
    sections=[('264 · Interaction in a compatible count',['A264','Support','Inversion']),
              ('265 · The Ising form',['A265','Exchange','Energy']),
              ('266 · Arithmetic and pressure',['Filter','Division','Arithmetic','Rows','Moment','Tail','Limit'])]
    index=['# Lean theorem index','','[Proof guide](PROOFS.md) · [Statements](verification/statements.log) · [Axiom audit](verification/axioms.log)','',
           f'{len(names)} public declarations, including supporting lemmas and coefficient certificates. The recurrence in A264 also serves Addendum 265.','']
    linked=0
    for label,mods in sections:
        index+=['## '+label,'']
        for mod in mods:
            subset=[(n,f,l) for n,f,l in names if f.stem==mod]
            linked+=len(subset)
            index+=[f'### {mod} · {len(subset)} declarations','']
            index+=[f'- [{n}]({f.as_posix()}#L{l})' for n,f,l in subset]+['']
    assert linked==len(names)==152
    (root/'THEOREMS.md').write_text('\n'.join(index))
    run(['lake','clean'])
    run(['lake','--wfail','build'],'build.log')
    version=run(['lake','env','lean','--version'],'toolchain.log')
    assert b'version 4.19.0,' in version
    run(['lake','env','lean','-DwarningAsError=true','Statements.lean'],'statements.log')
    audit=run(['lake','env','lean','-DwarningAsError=true','Audit.lean'],'axioms.log').decode()
    seen=set(re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)",audit))
    assert seen=={n for n,f,l in names},set(n for n,f,l in names)-seen
    deps=set()
    for fields in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',audit):
        deps.update(s.strip() for s in fields.split(','))
    assert deps <= {'propext','Quot.sound','Classical.choice'},deps
    print(len(seen),'public theorems.', sorted(deps))
    print(Counter(f.stem for n,f,l in names))
def rows(density, pressure):
    fresh=run([sys.executable,'rows.py',str(density),str(pressure)],cwd=checks)
    assert fresh.decode().splitlines()==(lean/'R2D'/'Rows.lean').read_text().splitlines()
    print('Lean rows reproduced from CSV.')
def main():
    if not __debug__: raise RuntimeError('Enable Python assertions')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true',help='also rerun the rooted calculation')
    p.add_argument('--reference',type=Path,help='compare the rerun against an external CSV')
    args=p.parse_args()
    audit()
    rows(checks/'density.csv',checks/'computed12.csv')
    run([sys.executable,'examples.py'],'examples.log',checks)
    if args.full or args.reference:
        ref=args.reference.resolve() if args.reference else checks/'computed12.csv'
        with tempfile.TemporaryDirectory() as td:
            d,p=Path(td)/'density.csv',Path(td)/'computed12.csv'
            out=run([sys.executable,'pressure.py','--order','12','--out',str(p),
                     '--density-out',str(d),'--reference',str(ref)],'rerun.log',checks)
            print(out.decode().strip().splitlines()[-1])
            rows(d,p)
    print('All requested checks passed.')
if __name__=='__main__':main()
