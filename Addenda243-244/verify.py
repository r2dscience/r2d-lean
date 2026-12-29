"""Verify this publication in a clean temporary project with Lean 4.19.0."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
RECORD = ROOT / 'verification'


def run(command, cwd):
    output = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, env={**os.environ, 'PYTHONDONTWRITEBYTECODE':'1'})
    if output.returncode:
        print(output.stdout, flush=True)
        output.check_returncode()
    return output.stdout


def normalize(report):
    def sort_names(m):
        return '[' + ', '.join(sorted(m[1].split(', '))) + ']'
    return sorted(re.sub(r'\[([A-Za-z., ]*)\]', sort_names, line.rstrip())
                  for line in report.splitlines() if line.strip())


def inventory(lean, audit):
    rows = []
    for file in sorted(lean.glob('R2D*/*.lean')):
        relative = file.relative_to(lean)
        module = '.'.join(relative.with_suffix('').parts)
        for i, line in enumerate(file.read_text(encoding='utf-8').splitlines(), 1):
            match = re.match(r'^(?:private )?theorem\s+(\S+)', line)
            if not match:
                continue
            name = match[1]
            found = [x for x in audit.splitlines() if x.startswith(module + '  ')
                     and x.split()[1].endswith('.' + name)]
            if len(found) != 1:
                raise ValueError((relative, i, name, found))
            _, full, axioms = found[0].split('  ', 2)
            rows.append([relative.as_posix(), str(i), full, normalize(axioms)[0]])
    if len({r[2] for r in rows}) != len(rows):
        raise ValueError('Repeated theorem name')
    return rows


def verify_hashes():
    lines = (ROOT/'SHA256SUMS').read_text(encoding='utf-8').splitlines()
    for line in lines:
        checksum, name = line.split('  ',1)
        if hashlib.sha256((ROOT/name).read_bytes()).hexdigest() != checksum:
            raise ValueError('Checksum differs for ' + name)
    print('Checked',len(lines),'SHA-256 hashes.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--numerical', action='store_true', help='Also check the finite examples.')
    parser.add_argument('--skip-hashes', action='store_true', help='For source development only.')
    args = parser.parse_args()
    if not args.skip_hashes:
        verify_hashes()
    with tempfile.TemporaryDirectory(prefix='r2d243244-') as tmp:
        dest = Path(tmp)/'lean'
        shutil.copytree(ROOT/'lean',dest,ignore=shutil.ignore_patterns('.lake','*.olean','*.ilean'))
        version = run(['lean','--version'],dest).strip()
        print(version)
        if 'version 4.19.0,' not in version:
            raise ValueError('Use the pinned Lean 4.19.0 distribution.')
        print(run(['lake','--wfail','build'],dest).strip())
        audit = run(['lake','env','lean','-DwarningAsError=true','Audit.lean'],dest)
        if normalize(audit) != normalize((RECORD/'axioms.txt').read_text(encoding='utf-8')):
            raise ValueError('Audit differs from the published audit.')
        print('\n'.join(audit.splitlines()[-2:]))
        actual = inventory(dest,audit)
        with (RECORD/'theorems.csv').open(newline='',encoding='utf-8') as f:
            expected = list(csv.reader(f))[1:]
        if actual != expected:
            raise ValueError('The inventory differs from the checked sources.')
        old = sum(r[0]=='R2D243/Readability.lean' for r in actual)
        b = sum(r[0].startswith('R2D244/') for r in actual)
        print(f'{len(actual)-b-old} named theorems for 243, {b} for 244 and {old} from 241.')
    if args.numerical:
        if not __debug__:
            raise ValueError('Use Python without optimization to enable all assertions.')
        out = run([sys.executable,'reproduce.py'], ROOT/'checks')
        if out.splitlines() != (RECORD/'examples.txt').read_text(encoding='utf-8').splitlines():
            raise ValueError('The example outputs differ.')
        print(out.strip())
    print('PASS')


if __name__=='__main__':
    main()
