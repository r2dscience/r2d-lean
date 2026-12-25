"""Run the complete Lean build and independent enumeration checks, using only Std."""
from pathlib import Path
import argparse, os, re, subprocess, sys

root=Path(__file__).resolve().parent
os.chdir(root)
def run(cmd):
    res=subprocess.run(cmd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if res.returncode:
        print(res.stdout,file=sys.stderr)
        raise SystemExit(res.returncode)
    return res.stdout.strip()

def declarations():
    values=[]
    files=sorted(Path("R2D211").glob("*.lean"))
    imports=set(re.findall(r'^import R2D211\.(\w+)',Path('R2D211.lean').read_text(),re.M))
    assert len(files)==13 and imports=={p.stem for p in files}
    for p in files:
        stack=[]
        for s in p.read_text().splitlines():
            t=s.split()
            if not t: continue
            if t[0] in ['namespace','section']:
                stack.append((t[0],t[1]))
            if t[0]=='end':
                assert stack.pop()[1]==t[1],p
            if t[0]=='theorem':
                values.append('.'.join([k for kind,k in stack if kind=='namespace']+[t[1]]))
        assert not stack,p
    assert len(set(values))==len(values)==126
    return values

def do_checks(record):
    if not __debug__: raise SystemExit('Python must run with assertions enabled.')
    names=declarations()
    audit='import R2D211\n\n'+'\n'.join('#print axioms '+v for v in names)+'\n'
    assert Path("Audit.lean").read_text()==audit
    source=next(Path("text").glob("addendum-211-*.md")).read_text()
    ids=re.findall(r'^\*\*Theorem (211\.\d+)\b',source,re.M)
    cors=re.findall(r'^\*\*Corollary (211\.\d+\.\d+)',source,re.M)
    assert ids==['211.'+str(i) for i in range(1,15)]
    assert cors==['211.'+str(i)+'.1' for i in [1,3,4,7,11,13]]
    assert re.findall(r'^\\qquad \(211\.(\d+)\)',source,re.M)==[str(i) for i in range(1,33)]
    log=[]
    def info(s): print(s,flush=True);log.append(s)
    version=run(['lake','env','lean','--version'])
    assert 'version 4.19.0,' in version
    info('R²D Addendum 211 | Josh E. Baker | author-approved for canon publication')
    info(version);info('Standard library only. No external Lean packages.')
    info('Manuscript index: 14 theorems, 6 corollaries, 32 numbered displays.')
    build=run(['lake','--wfail','build','R2D211'])
    assert 'sorry' not in build
    info('lake --wfail build R2D211: passed (13 modules).')
    tests=len(re.findall(r'^example\b',Path("Tests.lean").read_text(),re.M))
    assert tests==38
    opts=['lake','env','lean','-DwarningAsError=true']
    out=run(opts+['Tests.lean'])
    assert 'error:' not in out
    info(f'Lean regression examples: {tests} passed.')
    result=run(opts+['Audit.lean'])
    found=re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)",result,re.M)
    assert found==names, (set(names)-set(found),len(found))
    allowed={'propext','Classical.choice','Quot.sound'}
    axioms={name.strip() for s in re.findall(r'depends on axioms:\s*\[([^]]*)\]',result) for name in s.split(',')}
    assert axioms<=allowed and 'sorryAx' not in result,axioms
    info(f'Axiom audit: {len(found)} distinct named theorems checked.')
    info('Dependencies in the audit: '+', '.join(sorted(axioms))+'.')
    info(f"Declarations without axioms: {result.count('does not depend on any axioms')}.")
    for script in ['checks.py','more_checks.py']:
        info('\n'+script)
        info(run([sys.executable,script]))
    info('\nAll checks passed.')
    if record:
        p=Path('verification')
        p.mkdir(exist_ok=True)
        (p/'run.txt').write_text('\n'.join(log)+'\n')
        (p/'axioms.txt').write_text(result+'\n')
    else:
        saved=Path('verification/axioms.txt').read_text()
        assert saved.split()==result.split(), 'Axiom report does not match the distribution.'

if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--record',action='store_true',help='Write fresh reports in verification/.')
    do_checks(arg.parse_args().record)
