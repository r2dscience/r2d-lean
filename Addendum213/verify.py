"""Rebuild the addendum against installed Mathlib, then audit every named theorem."""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, sys, tempfile
BASE=Path(__file__).resolve().parent
os.chdir(BASE)
def run(*args, env=None):
    p=subprocess.run(args,capture_output=True,text=True,env=env)
    if p.returncode:
        sys.exit(p.stdout+p.stderr)
    return (p.stdout+p.stderr).strip()
def require(ok, msg):
    if not ok:
        sys.exit(msg)
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--record',action='store_true',help='Regenerate the audit commands and records')
    rec=ap.parse_args().record
    if not rec:
        for line in Path('SHA256SUMS').read_text().splitlines():
            digest,f=line.split('  ',1)
            require(hashlib.sha256(Path(f).read_bytes()).hexdigest()==digest,'Checksum mismatch '+f)
    lean=run('lean','--version')
    require('4.19.0' in lean, 'Use the pinned toolchain.')
    code=Path('R2D213.lean').read_text()
    units=re.findall(r'^import R2D213\.(\w+)',code,re.M)
    require({f.stem for f in Path('R2D213').glob('*.lean')}==set(units),'module mismatch')
    source={k:Path('R2D213',k+'.lean').read_text() for k in units}
    theorem_names=[]; examples=0
    for k,src in source.items():
        require(('namespace R2D213.'+k) in src,'namespace '+k)
        require(not re.search(r'\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\s',src,re.M),'unexpected declaration in '+k)
        theorem_names+=['R2D213.'+k+'.'+n for n in re.findall(r'^theorem (\w+)',src,re.M)]
        examples+=len(re.findall(r'^example\b',src,re.M))
    require(len(set(theorem_names))==len(theorem_names),'duplicate declarations')
    cmds='import R2D213\n\n'+''.join('#print axioms '+n+'\n' for n in theorem_names)
    if rec: Path('Audit.lean').write_text(cmds)
    require(cmds==Path('Audit.lean').read_text(),'audit list out of sync')
    # Build this project in a fresh directory. Never import an earlier project build.
    env=os.environ.copy()
    paths=[p for p in env.get('LEAN_PATH','').split(os.pathsep) if p and
           Path(p).resolve() not in (BASE, (BASE/'.lake/build/lib/lean').resolve())]
    require(paths,'Run with lake env python3 verify.py once Mathlib has been installed.')
    with tempfile.TemporaryDirectory() as tmp:
        env['LEAN_PATH']=os.pathsep.join([tmp]+paths)
        (Path(tmp)/'R2D213').mkdir()
        built=set()
        while len(built)<len(units):
            ready=[k for k in units if k not in built and set(re.findall(r'^import R2D213\.(\w+)',source[k],re.M))<=built]
            require(ready,'cyclic imports')
            for k in ready:
                f='R2D213/'+k
                run('lean','-DwarningAsError=true','-o',tmp+'/'+f+'.olean',f+'.lean',env=env)
                print('Checked '+k,flush=True)
                built.add(k)
        run('lean','-DwarningAsError=true','-o',tmp+'/R2D213.olean','R2D213.lean',env=env)
        audit=run('lean','-DwarningAsError=true','Audit.lean',env=env)
    found=re.findall(r"'(R2D213\.\w+\.\w+)' (?:depends on axioms|does not depend on any axioms)",audit)
    require(found==theorem_names,'audit output does not match the declaration list\n'+audit[:600])
    axioms={a.strip() for group in re.findall(r'depends on axioms: \[([^\]]*)\]',audit) for a in group.split(',')}
    require(axioms<={'propext','Quot.sound','Classical.choice'},'unexpected dependencies '+str(axioms))
    results=run(sys.executable,'checks.py')
    lines=['R²D Addendum 213 — The Form of Muscle | Josh E. Baker | Author-approved for canon publication',
           lean,'Mathlib v4.19.0 at c44e0c8ee63ca166450922a373c7409c5d26b00b',
           'Fresh direct Lean build, warnings as errors. All project modules and the root import passed.',
           f'{len(units)} modules, {len(theorem_names)} named theorems and supporting lemmas, {examples} regression examples.',
           'Axiom audit passed. Dependencies: '+', '.join(sorted(axioms))+'.',
           'No axioms required for '+str(audit.count('does not depend on any axioms'))+' declarations.',
           '',results,'','Calibration assumptions are inputs to the conditional physical theorem.']
    if rec:
        Path('verification').mkdir(exist_ok=True)
        Path('verification/axioms.txt').write_text(audit+'\n')
        Path('verification/run.txt').write_text('\n'.join(lines)+'\n')
    print('\n'.join(lines))
if __name__=='__main__': main()
