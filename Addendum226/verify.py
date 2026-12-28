"""Rebuild in a temporary folder and review proof dependencies and examples."""
import csv
import io
import re
import shutil
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODS = ('Comparison', 'Difference', 'Directional', 'Enclosure', 'FourCell', 'Frame', 'Order', 'Recount', 'Shell')

def call(folder,*args):
    result = subprocess.run(args, cwd=folder, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout.strip()

def index(folder, audit):
    dependencies={}
    for line in audit.splitlines():
        fields=line.split('  ',2)
        if fields[0] in MODS:
            dependencies[fields[1]]=fields[2]
    buf=io.StringIO()
    writer=csv.writer(buf,lineterminator='\n')
    writer.writerow(['file','line','visibility','theorem','dependencies'])
    counts=[0,0]
    for mod in MODS:
        path=folder/(mod+'.lean')
        for n,line in enumerate(path.read_text(encoding='utf8').splitlines(),1):
            m=re.match(r'^(private )?theorem ([^\s(]+)',line)
            if m:
                name='R2D.'+mod+'.'+m[2]
                private=bool(m[1])
                counts[private]+=1
                writer.writerow([path.name,n,'private' if private else 'public',name,dependencies[name]])
    assert counts==[167, 0]
    return buf.getvalue()

def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        if sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise ValueError('File differs from release '+name)
    records=ROOT/'verification'
    with tempfile.TemporaryDirectory(prefix='Space-Time-') as tmp:
        temp=Path(tmp)
        for name in ['lean-toolchain','lake-manifest.json','lakefile.toml','Audit.lean',
                     'checks.py',*(m+'.lean' for m in MODS)]:
            shutil.copyfile(ROOT/name,temp/name)
        version=call(temp,'lake','env','lean','--version')
        assert 'version 4.19.0,' in version
        print(version)
        print(call(temp,'lake','--wfail','build'))
        audit=call(temp,'lake','env','lean','-DwarningAsError=true','Audit.lean')
        assert sorted(audit.splitlines())==sorted((records/'axioms.txt').read_text(encoding='utf8').splitlines())
        print('\n'.join(audit.splitlines()[-2:]))
        assert index(temp,audit)==(records/'theorems.csv').read_text(encoding='utf8')
        print('167 named theorems matched the index.')
        print(call(temp,sys.executable,'-E','checks.py'))
        assert (temp/'verification/checks.csv').read_text()==(records/'checks.csv').read_text()
    print('PASS. Checksums, clean build, audit, source index and enumeration verified.')

if __name__=='__main__':
    verify()
