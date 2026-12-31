#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"
test -f ../partition/CrankCoords.olean
export LEAN_NUM_THREADS=1
ulimit -s 262144
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean ../optimal/{PartitionDP,PathCount,OrderedPath}.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp:$base/../partition"
for f in PartitionDP PathCount OrderedPath Roots RankPath CrankPath Conversion Frame FibrePaths Orientation RootRoute;do
  lean -o "$f.olean" "$f.lean"
  leanchecker -v "$f"
done
echo DONE
