"""Rebuild and audit the eight Addendum 219 modules in a fresh directory."""
from pathlib import Path
from hashlib import sha256
import csv
import io
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = ('R2D219.lean', 'Audit.lean', 'checks.py', 'lakefile.toml',
          'lean-toolchain', 'lake-manifest.json')
TABLES = ('cyclic.csv', 'contrast.csv', 'tides.csv')


def manifest():
    for line in (ROOT/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ',1)
        if sha256((ROOT/name).read_bytes()).hexdigest() != digest:
            raise ValueError('Digest mismatch for '+name)


def run(args, folder):
    result = subprocess.run(args, cwd=folder, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding='utf8')
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout.strip()


def catalogue(folder, audit):
    audited = {}
    for line in audit.splitlines():
        if line.startswith('R2D219.'):
            module, name, deps = line.split('  ', 2)
            audited[(module,name)] = deps
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator='\n')
    writer.writerow(['module file','source line','visibility','theorem','axiom dependencies'])
    counts = {'public':0,'private':0}
    for path in sorted((folder/'R2D219').glob('*.lean')):
        scope = 'R2D219.' + path.stem
        code = path.read_text(encoding='utf8')
        for lineno, line in enumerate(code.splitlines(),1):
            m = re.match(r'^(private )?theorem ([^\s(]+)', line)
            if not m:
                continue
            name = scope + '.' + m[2]
            visibility = 'private' if m[1] else 'public'
            writer.writerow([path.name,lineno,visibility,name,audited[(scope,name)]])
            counts[visibility] += 1
    if counts != {'public':90, 'private':5}:
        raise ValueError(counts)
    return buf.getvalue()


def compare_csv(saved, new):
    def rows(path):
        with path.open(newline='',encoding='utf8') as stream:
            return list(csv.reader(stream))
    a,b = rows(saved),rows(new)
    if a != b:
        raise ValueError('Regenerated table differs: '+saved.name)


def verify():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    manifest()
    with tempfile.TemporaryDirectory(prefix='R2D219-') as tmp:
        tmp = Path(tmp)
        for name in SOURCE:
            shutil.copyfile(ROOT/name,tmp/name)
        shutil.copytree(ROOT/'R2D219',tmp/'R2D219')
        version = run(['lake','env','lean','--version'],tmp)
        if 'version 4.19.0,' not in version:
            raise ValueError(version)
        print(version)
        print(run(['lake','--wfail','build','R2D219'],tmp))
        audit = run(['lake','env','lean','-DwarningAsError=true','Audit.lean'],tmp)
        records = ROOT/'verification'
        if sorted(audit.splitlines()) != sorted((records/'axioms.txt').read_text(encoding='utf8').splitlines()):
            raise ValueError('Axiom record differs')
        if catalogue(tmp,audit) != (records/'theorems.csv').read_text(encoding='utf8'):
            raise ValueError('Source theorem index differs')
        print('\n'.join(audit.splitlines()[-2:]))
        print('90 public theorems and five private helpers matched the source index.')
        print(run([sys.executable,'-E','checks.py'],tmp))
        for name in TABLES:
            compare_csv(records/name,tmp/'verification'/name)
        print('PASS. Manifest, build, audit, source index and three numerical tables verified.')


if __name__ == '__main__':
    verify()

