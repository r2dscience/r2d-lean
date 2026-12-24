#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
lake env lean -DwarningAsError=true Audit.lean | tee audit-local.txt
python3 audit.py
python3 checks.py
