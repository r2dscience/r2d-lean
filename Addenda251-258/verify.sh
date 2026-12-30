#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify.py
python3 -B examples/examples.py | tee verification/examples.txt
