#!/bin/sh
# Check against a prebuilt, local Mathlib. No network or remote compute.
set -eu
cd "$(dirname "$0")"
: "${MATHLIB_HOME:?set to a matching, locally built mathlib4}"
: "${LEAN_BIN:?set to local Lean 4.19.0 executable}"
mkdir -p receipts
export LEAN_PATH="$PWD:$MATHLIB_HOME/.lake/build/lib/lean"
for p in "$MATHLIB_HOME"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
export LEAN_BIN
"$LEAN_BIN" --version
"$LEAN_BIN" -o R2DFormalGen/Compatibility.olean R2DFormalGen/Compatibility.lean > receipts/Compatibility.log 2>&1
"$LEAN_BIN" -o R2DFormalGen/Profiles.olean R2DFormalGen/Profiles.lean > receipts/Profiles.log 2>&1
printf '%s\n' R2DFormalGen/Certificates[0-9][0-9].lean | xargs -P "${JOBS:-2}" -I '{}' sh -c '"$LEAN_BIN" -o "${1%.lean}.olean" "$1" > "receipts/$(basename "${1%.lean}").log" 2>&1 && echo "PASS $1" || { echo "FAIL $1"; cat "receipts/$(basename "${1%.lean}").log"; exit 1; }' _ '{}'
for m in Continuation BoundaryComposition BambooCounts; do
    "$LEAN_BIN" -o "R2DFormalGen/$m.olean" "R2DFormalGen/$m.lean" > "receipts/$m.log" 2>&1
    echo "PASS R2DFormalGen/$m.lean"
done
"$LEAN_BIN" -o R2DFormalGen.olean R2DFormalGen.lean > receipts/Root.log 2>&1
"$LEAN_BIN" Audit.lean > receipts/Audit.log 2>&1
if grep -E 'sorryAx|error:' receipts/Audit.log; then exit 1; fi
echo "PASS Root import and named theorem axiom audit"
python3 check_audit.py
