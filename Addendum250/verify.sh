#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p records
lean --version | tee records/lean-version.txt
lake build 2>&1 | tee records/build.log
python3 -B checks/audit.py | tee records/summary.txt
python3 -B checks/R2D-Quartic-Reciprocity-Check.py | tee records/numerics.txt

