#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
lake env lean -DwarningAsError=true Audit.lean | tee audit-local.txt
python3 - <<'PY'
from pathlib import Path
import re
s=Path('audit-local.txt').read_text()
names=re.findall(r"^'R2D193\.([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s,re.M)
expected=re.findall(r'^theorem (\w+)',Path('R2D193.lean').read_text(),re.M)
assert [n for n,_ in names]==expected
allowed={'propext','Quot.sound','Classical.choice'}
assert all(set(a.split(', ')) <= allowed for _,a in names if a)
assert not re.search(r'\b(sorry|admit)\b',Path('R2D193.lean').read_text())
print(f"PASS: {len(names)} named theorems; no project-specific axioms or sorryAx.")
PY
python3 checks.py
