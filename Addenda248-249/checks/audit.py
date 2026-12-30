"""Check all public theorems with Lean's #print axioms and write a source index."""
from pathlib import Path
import re, subprocess, sys

if not __debug__:
    sys.exit('Run with Python assertions enabled.')
modules = ['Passages','Compensation','Selections','PrimeAction','Direction','Renewal','Bridge','Realizations']
allowed = {'propext','Classical.choice','Quot.sound'}
entries, private, index = [], [], ['# Theorem index', '',
    'The order follows the source files. Each number is a source line in this edition.',
    'Public names are checked in [the axiom report](records/axioms.txt).', '']
assert set(modules) == {p.stem for p in Path('R2D').glob('*.lean')}
for mod in modules:
    path = Path('R2D') / (mod + '.lean')
    stack = []
    src = path.read_text()
    assert not re.search(r'(?m)^\s*(?:axiom|opaque|unsafe|sorry|admit)\b|\bsorry\b|\bnative_decide\b', src), path
    index += [f'## [{mod}]({path.as_posix()})', '', '| Line | Declaration |','|---:|---|']
    for line, s in enumerate(src.splitlines(), 1):
        if s.startswith('namespace '):
            stack.append(s.split()[1])
        if s.startswith('end '):
            assert stack.pop() == s.split()[1]
        m = re.match(r'^(private )?theorem ([^\s({:]+)', s)
        if m:
            name = '.'.join(stack + [m[2]])
            (private if m[1] else entries).append(name)
            index += [f'| {line} | {m[1] or ""}`{name}` |']
    assert not stack
    index += ['']
assert entries and len(entries) == len(set(entries))
assert len(entries)+len(private) == sum(len(re.findall(r'(?m)^\s*(?:private\s+)?theorem\s+',p.read_text())) for p in Path('R2D').glob('*.lean'))
Path('THEOREMS.md').write_text('\n'.join(index))
audit = Path('checks/Audit.lean')
audit.write_text('import R2D\n\n' + ''.join('#print axioms ' + t + '\n' for t in entries))
out = subprocess.run(['lake','env','lean',str(audit)], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
Path('records/axioms.txt').write_text(out.stdout)
if out.returncode:
    print(out.stdout)
    sys.exit(out.returncode)
used = set()
reports = {}
for m in re.finditer(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",out.stdout):
    deps = set(re.findall(r'[\w.]+',m[2] or ''))
    assert m[1] not in reports, m[1]
    assert deps <= allowed, (m[1], deps)
    used |= deps
    reports[m[1]]=deps
assert set(reports) == set(entries), set(reports) ^ set(entries)
print('Verified public theorem declarations:', len(entries))
print('Private auxiliary theorems excluded from that total:', len(private))
for mod in modules:
    print(f'  R2D.{mod}:',sum(t.startswith('R2D.'+mod+'.') for t in entries))
print('Public theorems using no axioms:', sum(not v for v in reports.values()))
print('Union of reported axioms:', ', '.join(sorted(used)) or 'none')
print('No unapproved axiom dependencies found.')

