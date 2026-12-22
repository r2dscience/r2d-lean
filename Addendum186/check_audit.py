"""Validate the named theorem audit and certificate count, offline."""
from pathlib import Path
import re
p = Path(__file__).resolve().parent
text = (p / 'receipts/Audit.log').read_text()
assert len(text.splitlines()) == 805
assert 'sorryAx' not in text and 'error:' not in text
used = set()
for m in re.finditer(r'depends on axioms: \[([^\]]*)\]', text):
    used.update(x.strip() for x in m.group(1).split(',') if x.strip())
assert used <= {'propext', 'Classical.choice', 'Quot.sound'}, used
certs = list((p/'R2DFormalGen').glob('Certificates[0-9][0-9].lean'))
assert len(certs) == 15
assert sum(f.read_text().count('target :=') for f in certs) == 12404
assert sum(f.read_text().count('theorem excluded') for f in certs) == 375
assert sum(f.read_text().count('theorem verified') for f in certs) == 375
assert text.count('does not depend on any axioms') == 13
print('PASS: 805 named results, 375 verified/excluded certificate pairs, 12,404 steps.')
print('Axioms used:', ', '.join(sorted(used)))
