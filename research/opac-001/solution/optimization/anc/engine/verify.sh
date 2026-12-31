#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 LEAN_PATH=.:../codecs:../partition:../optimal
ulimit -s 262144
for m in Deck DiagramCost Codec Execute Reference Safety Board Complete Inventory Advance;do
 lean -o "$m.olean" "$m.lean"
 leanchecker -v "$m"
done
bash ../alignment/verify.sh
