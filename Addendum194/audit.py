from pathlib import Path
import re
source = Path("R2D194.lean").read_text()
expected = re.findall(r'^theorem (\w+)', source, re.M)
audit = Path("audit-local.txt").read_text()
rows = re.findall(r"^'R2D194\.([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit, re.M)
assert [n for n,_ in rows] == expected, (len(rows),len(expected))
allowed = {"propext","Quot.sound","Classical.choice"}
assert all(set(a.split(", ")) <= allowed for _,a in rows if a)
assert not re.search(r'\b(sorry|admit)\b', source)
print(f"PASS: {len(rows)} named theorems; no project-specific axioms or sorryAx.")
