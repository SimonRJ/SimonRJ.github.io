#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.:../engine:../codecs:../partition:../optimal LEAN_NUM_THREADS=1
ulimit -s 262144
for m in LinkBase Align Reserve Convolution Counts Certify Runtime CensusPath CensusMatch Feasible Progressions CoordinatesExec MirrorSlot SlotIndex RotationExec Dynamics LawsExec Price BoundExec OptimalExec EndToEnd Initial InitialCases Codings Rounding Variants RankTables BitTable BitPaths BitDeck BitConvert BitTotal; do
 lean -s262144 -o "$m.olean" "$m.lean"
 leanchecker -v "$m"
done
echo DONE
