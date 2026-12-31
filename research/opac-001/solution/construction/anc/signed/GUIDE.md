# Explicit rank cycles for OPAC-001 in Lean 4

Simon Watts · Lean 4.37.1 · no Mathlib

- **DirectMain.lean** states and proves the result. `OPAC5 k` and `OPAC7 k` hold for every natural number k.
- **DirectRank.lean** builds the walk on labelled partitions and the resulting rules on single partitions.
- **Direct.lean** contains the rounds that turn labels into partners. **Reflect.lean** proves the properties of conjugation.
- **Descent.lean** and **Outside.lean** contain the signed matches behind the walk.
- **EntryPoints.lean** prints the types and axioms of the main declarations.

`lake build` compiles all 63 files. `lake env lean EntryPoints.lean` prints the axiom report. `bash verify.sh` builds the same files without Lake and replays them with leanchecker.

After verify.sh, `LEAN_PATH=. lean --run One.lean 5 next 7 2` prints the successor of 7 + 2.
