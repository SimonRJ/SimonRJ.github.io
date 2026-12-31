#!/usr/bin/env bash
# Run from any folder. Only temporary compiler outputs are removed.
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp ./*.lean verifyUniversal.sh lean-toolchain "$d/"
cd "$d"
export LEAN_PATH="$PWD"
ulimit -s 262144
lean --version | grep -F 'version 4.37.1,'
objects=()
for f in Certificates Splice Support Matching Words Dyson Lattice Lower Assembly Intervals Beads Franklin Bridge Tiles Network Walk Cover Decs Functional Cells Slice Weighted Groups Flat Reflect Third Ports Cross Decor Tables EndTable Orbit Lateral LatticeExit Outside Marks Descent Universal Select Pick Unlabel Cycles Main Naturality ModifiedRank Nine Reflections Jumps Steps Cuts; do
  echo "Compiling $f"
  lean -s262144 -c "$f.c" -o "$f.olean" "$f.lean"
  leanc -O1 -c "$f.c" -o "$f.o"
  objects+=("$f.o")
done
for f in Runtime CycleTest Example9; do
  lean -s262144 -c "$f.c" "$f.lean"
  leanc -O1 -c "$f.c" -o "$f.o"
  leanc "${objects[@]}" "$f.o" -o "$f"
  "./$f"
done
