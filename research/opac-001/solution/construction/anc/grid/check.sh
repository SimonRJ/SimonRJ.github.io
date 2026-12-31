#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=2
ulimit -s 262144
lean --version
while read -r f; do
  echo "Checking $f"
  lean -s262144 -o "$f.olean" "$f.lean"
  leanchecker -v "$f"
done < modules
