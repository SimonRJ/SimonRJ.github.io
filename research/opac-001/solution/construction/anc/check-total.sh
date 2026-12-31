#!/usr/bin/env bash
# Run from a fresh source extraction with Lean 4.37.1.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 LEAN_PATH=.:signed
ulimit -s 262144
lean --version
( cd signed; export LEAN_PATH=.; python3 build.py DirectMain DirectCounts
  for f in *.olean;do leanchecker -v "${f%.olean}";done )
python3 signed/build.py HybridTotal
for f in *.olean;do leanchecker -v "${f%.olean}";done
lean drivers/RunCycle.lean
lean drivers/TotalCheck.lean
echo PASS
