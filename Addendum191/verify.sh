#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN_BIN="${LEAN_BIN:-lean}"
"$LEAN_BIN" --version
"$LEAN_BIN" R2D191.lean
# Use a fresh temporary directory so no pre-existing oleans are trusted.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp R2D191.lean "$tmp"
python3 - "$tmp/R2D191.lean" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1])
s=p.read_text()
names=re.findall(r'^theorem (\w+)',s,re.M)
assert names and len(names)==len(set(names))
p.write_text(s+'\n'+'\n'.join('#print axioms R2D191.'+x for x in names)+'\n')
PY
"$LEAN_BIN" "$tmp/R2D191.lean"
python3 checks.py
