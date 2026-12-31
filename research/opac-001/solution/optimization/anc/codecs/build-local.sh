#!/bin/bash
set -eu
export LEAN_PATH=.:../partition:../optimal
for m in Roots RankPath CrankPath Conversion Frame FibrePaths Orientation RootRoute; do
  lean -o "$m.olean" "$m.lean"
done
