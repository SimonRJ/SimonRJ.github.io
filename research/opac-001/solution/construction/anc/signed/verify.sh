#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=2
ulimit -s 262144
lean --version
python3 build.py EntryPoints DirectReflections DirectCounts RoundRate RoundSharp DirectNine One
for f in *.lean;do leanchecker -v "${f%.lean}";done
echo PASS
