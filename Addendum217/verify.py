"""Rebuild and audit Addendum 217 using only Lean 4.19.0, Lake and Python 3.10+.
Run python3 verify.py from a clean extraction. No network or Mathlib required.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import contextlib, csv, hashlib, io, re, shutil, subprocess, sys
sys.dont_write_bytecode = True
from scripts.check_counts import check

HERE = Path(__file__).resolve().parent
PROOF = HERE / 'verification'
ALLOWED = {'propext','Classical.choice','Quot.sound'}
SUB = {'Calibration217':'Calibration.', 'Examples217':'Examples.', 'Attention217':'Attention.'}
def call(wd,*args):
    p = subprocess.run(args,cwd=wd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       encoding='utf8',check=False)
    if p.returncode or re.search('(?:sorryAx|warning:|error:)',p.stdout):
        raise RuntimeError(p.stdout)
    return p.stdout

def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def validate_files():
    files = (HERE/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    for line in files:
        h, rel = line.split('  ',1)
        if digest(HERE/rel)!=h: raise ValueError('Checksum mismatch: '+rel)
    print('Source and record hashes match:',len(files))

def audit():
    with TemporaryDirectory(prefix='r2d217-') as scratch:
        tmp = Path(scratch)
        for fn in ('R2D.lean','Audit.lean','lean-toolchain','lakefile.toml','lake-manifest.json'):
            shutil.copy(HERE/fn,tmp/fn)
        shutil.copytree(HERE/'R2D',tmp/'R2D')
        version = call(tmp,'lean','--version').strip()
        if 'version 4.19.0,' not in version: raise RuntimeError(version)
        print(version)
        output = call(tmp,'lake','build')
        print(output.strip())
        print(call(tmp,'lake','env','lean','-DwarningAsError=true','Audit.lean').strip())
        axiom_lines=[]
        table=io.StringIO()
        writer=csv.writer(table,lineterminator='\n')
        writer.writerow(['file','line','visibility','theorem','axioms'])
        counts={'public':0,'private':0}
        for f in sorted((tmp/'R2D').glob('*.lean')):
            text=f.read_text(encoding='utf8')
            if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',text):
                raise ValueError('Forbidden token in '+f.name)
            entries=[]
            for i,line in enumerate(text.splitlines(),1):
                m=re.match(r'^(private )?theorem\s+([^\s:(]+)',line)
                if not m: continue
                v='private' if m[1] else 'public'
                name='R2D.Addendum217.'+SUB.get(f.stem,'')+m[2]
                entries.append((i,v,name))
            # Audit within the declaring module, so even private names resolve.
            f.write_text(text+'\n'+''.join('#print axioms '+e[2]+'\n' for e in entries),encoding='utf8')
            ax=call(tmp,'lake','env','lean','-DwarningAsError=true',str(f.relative_to(tmp)))
            results=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",ax)
            if len(results)!=len(entries): raise RuntimeError(f.name+'\n'+ax)
            axiom_lines.append('## '+f.name)
            for (ln,v,name),(observed,items) in zip(entries,results):
                if not (observed==name or v=='private' and observed.endswith('.'+name)):
                    raise ValueError((observed,name))
                used={item.strip() for item in items.split(',') if item.strip()}
                if used-ALLOWED: raise ValueError((name,used))
                counts[v]+=1
                refs=', '.join(sorted(used))
                writer.writerow([f.relative_to(tmp).as_posix(),ln,v,name,refs])
                axiom_lines.append(name+' ['+v+'] '+(refs or 'none'))
        print('Audited named Lean theorems:',counts)
        print('Axiom allowlist:',', '.join(sorted(ALLOWED)))
        return table.getvalue(),'\n'.join(axiom_lines)+'\n'

def main():
    if not __debug__: raise RuntimeError('Run Python with assertions enabled.')
    record=sys.argv[1:]==['--record']
    if sys.argv[1:] and not record: raise SystemExit('Usage: python3 verify.py [--record]')
    if not record:validate_files()
    log=io.StringIO()
    try:
        with contextlib.redirect_stdout(log):
            table,axioms=audit()
            data=check()
            print('PASS')
    finally:
        print(log.getvalue(),end='')
    artifacts={'theorems.csv':table,'axioms.txt':axioms,'tables.csv':data}
    if record:artifacts['run.txt']=log.getvalue()
    for name,value in artifacts.items():
        target=PROOF/name
        if record:target.write_text(value,encoding='utf8')
        elif value!=target.read_text(encoding='utf8'):raise ValueError('Changed record: '+name)
    if record:
        files=[f for f in sorted(HERE.rglob('*')) if f.is_file() and
               f.relative_to(HERE).parts[0] not in {'print','.lake','SHA256SUMS'} and
               '__pycache__' not in f.parts and f.name!='.DS_Store']
        (HERE/'SHA256SUMS').write_text(''.join(digest(f)+'  '+f.relative_to(HERE).as_posix()+'\n'
                                           for f in files),encoding='utf8')
    else:print('Theorem index, axiom audit and finite table counts match the archived records.')

if __name__=='__main__':
    main()
