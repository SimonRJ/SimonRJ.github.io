#!/bin/bash
cd "$(dirname "$0")"
set -euo pipefail
export LEAN_NUM_THREADS=1
export LEAN_PATH=.:signed
ulimit -s 262144
( cd signed;export LEAN_PATH=.; printf '%s\n' *.olean|sed 's/\.olean$//'|xargs -P4 -n1 bash -ec 'lean -c "$0.c" "$0.lean" && leanc -O1 -c "$0.c" -o "$0.o"' )
printf '%s\n' *.olean|sed 's/\.olean$//'|xargs -P3 -n1 bash -ec 'lean -c "$0.c" "$0.lean" && leanc -O1 -c "$0.c" -o "$0.o"'
lean -c driver.c drivers/RunCycle.lean
leanc -O1 driver.c $(printf "%s\n" *.olean |sed "s|.olean$|.o|") signed/*.o -o runCycle
python3 drivers/check_cycles.py
