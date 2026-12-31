#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.:signed LEAN_NUM_THREADS=1
ulimit -s 262144
for i in StripBlock SelectStrip Residual Extension Coordinates Hybrid Patch Movement Measure Packing Savings Coverage FirstLoss Tails Distance Balance Moments Corollary ResidualCount RealCuts SmallFigures CachedNine FirstWires NineCycle SignedNine SeriesKernel TableShares Logged Recorded Networks RoundData RecordedRounds AccessData AccessSummary Truncation HookCodes ResidualDeck ResidualPopulation TotalPopulation PopulationShares WireIndex TraceWalk TraceMap AccessTrace HybridRun HybridTotal HybridTable;do
 lean -o "$i.olean" "$i.lean"
 leanchecker -v "$i"
done
