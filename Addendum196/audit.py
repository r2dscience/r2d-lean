"""Check the named Lean theorem audit. Does not replace Lean compilation."""
import re
from pathlib import Path
p=Path(__file__).resolve().parent
src=(p/'R2D196.lean').read_text()
names=re.findall(r'^theorem (\w+)',src,re.M)
assert len(names)==24 and len(set(names))==24
assert not re.search(r'\b(sorry|admit|axiom)\b',src)
audit=(p/'audit-local.txt').read_text()
found={}
for line in audit.splitlines():
    m=re.fullmatch(r"'R2D196\.(\w+)' depends on axioms: \[(.*)\]",line)
    if m:
        found[m[1]]=set(m[2].split(', ')) if m[2] else set()
    else:
        m=re.fullmatch(r"'R2D196\.(\w+)' does not depend on any axioms",line)
        assert m,line
        found[m[1]]=set()
assert set(names)==set(found)
assert all(v <= {'propext','Quot.sound','Classical.choice'} for v in found.values())
print(f'{len(names)} named theorems; all audited; standard axioms only.')
