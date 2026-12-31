#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp *.lean "$d/"
cp Components.lean.txt "$d/Components.lean"
cd "$d"
export LEAN_PATH="$PWD"
ulimit -s 262144
for f in Certificates Splice Support Matching Words Dyson Lattice Lower Assembly Intervals Beads Franklin Bridge Tiles Network Walk Cover Decs Functional Cells Slice Weighted Groups Flat Reflect Third Ports Cross Decor Tables EndTable Orbit Lateral LatticeExit Outside Marks Descent Universal Select Pick Unlabel Cycles Main Components; do
  lean -s262144 -c "$f.c" -o "$f.olean" "$f.lean" >&2
  leanc -O2 -c "$f.c" -o "$f.o"
done
leanc ./*.o -o run
./run
