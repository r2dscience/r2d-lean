"""Rebuild the proofs and recheck the archived experiment without altering its data."""
import csv, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
root=Path(__file__).resolve().parent
env=os.environ.copy()
for var in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'):
    env.pop(var,None)
env['PYTHONUTF8']='1'
env['PYTHONDONTWRITEBYTECODE']='1'

def run(folder,*cmd):
    print('$',' '.join(str(x) for x in cmd),flush=True)
    return subprocess.check_output(cmd,cwd=folder,env=env,text=True,encoding='utf-8')

def read(p):
    return p.read_text(encoding='utf-8')

def named(folder,audit):
    names={tuple(l.split()[:2]) for l in audit.splitlines() if l.startswith('R2D')}
    total=0
    for f in sorted((folder/'R2D216').glob('*.lean')):
        for t in re.findall(r'^(?:private )?theorem (\w+)',read(f),re.M):
            hits=[nm for mod,nm in names if mod=='R2D216.'+f.stem and nm.endswith('.'+t)]
            assert len(hits)==1,(f,t,hits)
            total+=1
    assert total==55
    return total

def check():
    if not __debug__:raise RuntimeError('Use Python with assertions enabled.')
    manifest=root/'SHA256SUMS'
    if manifest.exists():
        for line in read(manifest).splitlines():
            digest,file=line.split('  ',1)
            if digest!=hashlib.sha256((root/file).read_bytes()).hexdigest():
                raise ValueError('File changed: '+file)
    with TemporaryDirectory(prefix='r2d216-') as tmp:
        d=Path(tmp)
        for f in ['lakefile.toml','lean-toolchain','lake-manifest.json','Audit.lean','R2D216.lean','certificate.py']:
            shutil.copyfile(root/f,d/f)
        for name in ['R2D214','R2D216','experiment']:
            shutil.copytree(root/name,d/name,ignore=shutil.ignore_patterns('__pycache__','*.olean','sessions'))
        log=run(d,'lean','--version')+run(d,'lake','--version')+run(d,'lake','--wfail','build','R2D216')
        audit=run(d,'lake','env','lean','-DwarningAsError=true','Audit.lean')
        assert 'PASS. 14 modules' in audit
        total=named(d,audit)
        log+='\n'.join(audit.splitlines()[-2:])+'\n'
        log+=f'Found all {total} explicit theorem declarations in the eight new modules (including private helpers).\n'
        log+=run(d,sys.executable,'--version')
        log+=run(d,sys.executable,'certificate.py')
        assert (root/'verification/questions.csv').read_bytes()==(d/'verification/questions.csv').read_bytes()
        ex=d/'experiment'
        for name in ('checks','score','exhaust','revision'):
            log+=run(ex,sys.executable,name+'.py')
        for fname in ('forecasts.csv','census.csv'):
            assert (ex/'records'/fname).read_bytes()==(root/'experiment/records'/fname).read_bytes()
        sys.path.insert(0,str(ex))
        sys.dont_write_bytecode=True
        from discovery import items,batches,query
        from instrument import mate,canon
        from discovery import words
        rec=json.loads(read(ex/'records/discovery.json'))
        assert rec['batches']==[batches(i) for i in (1,2,3)] and rec['items']==items()
        assert rec['unscored']==[['CCCCCCC',query('CCCCCCC')]]
        assert all(mate(words[x])==canon(words[y]) for x,y in zip('ABCDEF','FBDCEA'))
        with (d/'verification/questions.csv').open(encoding='utf-8') as fp:
            qs=list(csv.DictReader(fp))
        assert len(qs)==len(set(r['Question'] for r in qs))==426
        assert len(set(r['Full row changed'] for r in qs))==426
        assert Counter(r['True answer'] for r in qs)=={'YES':84,'NO':342}
        assert all(query(r['Question'])==r['True answer'] and query(r['Full row changed'])==r['True answer'] for r in qs)
        log+='All 426 certificate readings agree with the cyclic-record instrument. All pilot tables reproduced.\n'
        print(log,end='')
        if '--record' in sys.argv:
            (root/'verification/axioms.txt').write_text(audit,encoding='utf-8')
            (root/'verification/run.txt').write_text(log,encoding='utf-8')

if __name__=='__main__':check()
