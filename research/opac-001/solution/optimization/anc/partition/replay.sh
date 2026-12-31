#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
ulimit -s 262144
files=$(sed -n 's/^for f in \(.*\); do/\1/p' verifyUniversal.sh | head -n 1)
test -n "$files"
for f in $files; do
  leanchecker -v "$f"
done
