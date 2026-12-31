#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=2
ulimit -s 262144
bash check.sh | tee local-replay.txt
for s in Checking replaying; do
  awk -v s="$s" '$1 == s {print $2}' local-replay.txt | diff -u modules -
done
lean -s262144 Audit.lean | tee local-audit.txt
lean -s262144 Examples.lean > local-examples.txt
diff -u examples.txt local-examples.txt
lean -s262144 --run Run.lean cycle 5 7 2
lean -s262144 --run Run.lean cycle 7 4 4 4
echo 'Replay, audit and examples passed.'
