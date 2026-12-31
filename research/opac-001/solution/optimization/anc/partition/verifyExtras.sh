#!/usr/bin/env bash
# Run after verifyUniversal.sh. The Python checks use only the standard library.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
ulimit -s 262144
output=$(mktemp)
trap 'rm -f "$output"' EXIT
lean -s262144 EntryPoints.lean
lean -s262144 ReflectionTests.lean
lean -s262144 --run Check.lean > "$output"
python3 Support.py "$output"
for f in Finite Injection Width Crank Core; do
  python3 "$f.py"
done
python3 check_five.py 700
python3 check_seven.py 700
python3 check_products.py
python3 repair.py DissectBook.lean
lean -s262144 Demo.lean
lean -s262144 Trace.lean
