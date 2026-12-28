"""Check an unpacked copy with Python 3.10+ and Lean 4.19.0.
Default: hashes, a fresh Lake build, axiom audit, theorem inventory.
Use --numerical to add the separate SymPy and NumPy reproductions.
"""
import argparse, csv, hashlib, io, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT=Path(__file__).resolve().parent

def run(cmd,cwd):
    result=subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
        env={**os.environ,'OPENBLAS_NUM_THREADS':'1','PYTHONDONTWRITEBYTECODE':'1',
             'OMP_NUM_THREADS':'1'},text=True)
    if result.returncode:
        print(result.stdout)
        result.check_returncode()
    return result.stdout

def inventory(lean,audit):
    rows=[]
    for path in sorted(lean.glob('*.lean')):
        if path.stem=='Audit':
            continue
        for i,line in enumerate(path.read_text(encoding='utf-8').splitlines(),start=1):
            m=re.match(r"^(?:private )?theorem\s+(\S+)",line)
            if not m:
                continue
            hits=[s for s in audit.splitlines() if s.startswith(path.stem+'  ') and
                  s.split()[1].endswith('.'+m[1])]
            if len(hits)!=1:
                raise RuntimeError((path.name,i,m[1],hits))
            module,name,ax=hits[0].split('  ',2)
            rows.append((module+'.lean',str(i),name,ax))
    if len(rows)!=250 or len(set(t[2] for t in rows))!=len(rows):
        raise RuntimeError('Named theorem count or uniqueness failed')
    return rows

def manifest():
    p=ROOT/'SHA256SUMS'
    count=0
    for item in p.read_text(encoding='utf-8').splitlines():
        digest,name=item.split('  ',1)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError('Changed file '+name)
        count+=1
    print('Verified',count,'SHA-256 checksums.',flush=True)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--numerical',action='store_true')
    a.add_argument('--skip-hashes',action='store_true',help='Rebuild after intentionally editing the text.')
    opts=a.parse_args()
    if not opts.skip_hashes:manifest()
    with tempfile.TemporaryDirectory(prefix='r2d-') as tmp:
        dest=Path(tmp)/'lean'
        shutil.copytree(ROOT/'lean',dest,ignore=shutil.ignore_patterns('.lake','*.olean','*.ilean'))
        version=run(['lean','--version'],dest).strip()
        print(version,flush=True)
        if 'version 4.19.0,' not in version:
            raise RuntimeError('Please run with the pinned Lean 4.19.0 toolchain.')
        log=run(['lake','--wfail','build'],dest)
        print(log.strip(),flush=True)
        audit=run(['lake','env','lean','-DwarningAsError=true','Audit.lean'],dest)
        print('\n'.join(audit.splitlines()[-2:]),flush=True)
        rows=inventory(dest,audit)
        with (ROOT/'verification/theorems.csv').open(encoding='utf-8',newline='') as f:
            expected=list(csv.reader(f))[1:]
        if [list(t) for t in rows]!=expected:
            raise RuntimeError('The named theorem inventory differs.')
        print(len(rows),'named theorems match their audited declarations.',flush=True)
    if opts.numerical:
        if not __debug__: raise RuntimeError('Use Python with assertions enabled.')
        for name in ('closures','verify','spectral_006','compare_006'):
            print('Running numerical/'+name+'.py',flush=True)
            t=run([sys.executable,name+'.py'],ROOT/'numerical')
            if name in ['closures','verify']:
                if t.splitlines()!=(ROOT/'verification'/(name+'.txt')).read_text().splitlines():
                    raise RuntimeError('Exact finite results differ for '+name)
            print(t.strip(),flush=True)
    print('PASS')

if __name__=='__main__':main()
