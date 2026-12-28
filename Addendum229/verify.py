"""Clean Lean build, theorem audit, source index and independent enumerations."""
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
MODS = ('Calibration', 'Decisions', 'Eight', 'Growth', 'Minimality', 'Phases', 'Substitution')
EXPECTED = (89, 0)
INPUTS = ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml', 'Audit.lean',
          'checks.py', *(m + '.lean' for m in MODS))


def call(folder, *args):
    result = subprocess.run(args, cwd=folder, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding='utf-8')
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout.strip()


def index(folder, audit):
    dependencies = {}
    for line in audit.splitlines():
        fields = line.split('  ', 2)
        if fields[0] in MODS:
            dependencies[fields[0], fields[1]] = fields[2]
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator='\n')
    writer.writerow(['file', 'line', 'visibility', 'theorem', 'dependencies'])
    counts = [0, 0]
    for mod in MODS:
        path = folder / (mod + '.lean')
        source = path.read_text(encoding='utf8')
        namespace, = re.findall(r'^namespace (\S+)\s*$', source, re.M)
        for n, line in enumerate(source.splitlines(), 1):
            match = re.match(r'^(private )?theorem ([^\s(]+)', line)
            if match:
                name = namespace + '.' + match[2]
                private = bool(match[1])
                counts[private] += 1
                writer.writerow([path.name, n, 'private' if private else 'public',
                                 name, dependencies[mod, name]])
    assert tuple(counts) == EXPECTED, counts
    return buf.getvalue()


def rebuild():
    with tempfile.TemporaryDirectory(prefix='R2D-229-') as tmp:
        temp = Path(tmp)
        for name in INPUTS:
            shutil.copyfile(ROOT / name, temp / name)
        version = call(temp, 'lake', 'env', 'lean', '--version')
        assert 'version 4.19.0,' in version
        build = call(temp, 'lake', '--wfail', 'build')
        audit = call(temp, 'lake', 'env', 'lean', '-DwarningAsError=true', 'Audit.lean')
        catalog = index(temp, audit)
        checks = call(temp, sys.executable, '-E', 'checks.py')
        table = (temp / 'verification/checks.csv').read_text(encoding='utf8')
    records = {'axioms.txt': audit + '\n', 'theorems.csv': catalog,
               'checks.txt': checks + '\n', 'checks.csv': table}
    report = [version, build, *audit.splitlines()[-2:],
              f'{sum(EXPECTED)} named theorems matched the index.', checks]
    return records, '\n'.join(report) + '\n'


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for line in (ROOT / 'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ', 1)
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise ValueError('File differs from release ' + name)
    records, report = rebuild()
    for name, computed in records.items():
        expected = (ROOT / 'verification' / name).read_text(encoding='utf8')
        if name == 'axioms.txt':
            assert sorted(computed.splitlines()) == sorted(expected.splitlines()), name
        else:
            assert computed == expected, name
    print(report, end='')
    print('PASS. Checksums, clean build, audit, source index and enumeration verified.')


if __name__ == '__main__':
    verify()
