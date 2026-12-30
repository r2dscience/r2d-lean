#!/usr/bin/env python3
"""Build in a fresh tree. Use --mathlib-dir PATH for an installed v4.19.0 Mathlib checkout."""
from pathlib import Path
import argparse, hashlib, os, shutil, subprocess, sys, tempfile
ROOT = Path(__file__).resolve().parent
MATH=['Characters247','Primes247','Jacobi247','Cyclotomic247','Synthesis247']
def check_hashes():
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        h, rel = line.split('  ', 1)
        if hashlib.sha256((ROOT/rel).read_bytes()).hexdigest()!=h:
            raise RuntimeError('Hash mismatch for '+rel)
    print('Packaged files match SHA256SUMS.')
def run(args,cwd,env=None):
    text=subprocess.run(args,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if text.returncode:
        print(text.stdout)
        raise SystemExit(text.returncode)
    return text.stdout
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--mathlib-dir',type=Path,help='Mathlib checkout, cached using Lake')
    p.add_argument('--record',type=Path,help='Write audit records to a new directory outside this package')
    opts=p.parse_args()
    if opts.record:
        opts.record=opts.record.resolve()
        if opts.record==ROOT or ROOT in opts.record.parents:
            raise SystemExit('Save new verification records outside the package.')
        opts.record.mkdir(parents=True,exist_ok=True)
    check_hashes()
    def log(name,s):
        if opts.record: (opts.record/name).write_text(s)
    def check_audit(folder,audit):
        lines=audit.splitlines()
        if not any(l.startswith('PASS.') for l in lines):
            raise RuntimeError('Missing audit summary')
        print('\n'.join(lines[-2:]))
        log(folder+'-axioms.txt',audit)
    with tempfile.TemporaryDirectory() as t:
        work=Path(t)
        for d in ('lean','mathlib'):
            shutil.copytree(ROOT/d,work/d,ignore=shutil.ignore_patterns('.lake','*.olean','*.ilean','*.c'))
        lean=work/'lean'
        ver=run(['lean','--version'],lean)
        if 'version 4.19.0,' not in ver: raise RuntimeError(ver)
        print(ver.strip())
        msg=run(['lake','--wfail','build'],lean)
        print('Clean Lean build passed.')
        log('core-build.txt',ver+msg)
        check_audit('core',run(['lake','env','lean','-DwarningAsError=true','Audit.lean'],lean))
        if opts.mathlib_dir:
            root=opts.mathlib_dir.resolve()
            if (root/'lean-toolchain').read_text().strip()!='leanprover/lean4:v4.19.0':
                raise RuntimeError('Expected a Mathlib v4.19.0 build.')
            m=work/'mathlib'
            paths=[m,lean/'.lake/build/lib/lean',root/'.lake/build/lib/lean']
            paths.extend(sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean')))
            env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
            history=[ver.strip(),'Mathlib v4.19.0']
            for mod in MATH:
                cmd=['lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean']
                run(cmd,m,env)
                history.append(' '.join(cmd)+'  PASS')
                print(mod,'passed.')
            log('mathlib-build.txt','\n'.join(history)+'\n')
            check_audit('mathlib',run(['lean','-DwarningAsError=true','AuditMathlib.lean'],m,env))
        else:
            print('Mathlib supplement skipped. Use --mathlib-dir for the full verification.')
        result=run([sys.executable,'-B',str(ROOT/'checks/reproduce.py')],work)
        log('examples.txt',result)
        print(result.strip())
        print('PASS')
if __name__=='__main__': main()
