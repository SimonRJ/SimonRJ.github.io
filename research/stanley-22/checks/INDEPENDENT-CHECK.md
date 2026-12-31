# Independent check, 18 December 2026

Claude (Anthropic) rechecked the Stanley-22 Lean project at commit
`94025f8613f30c5daa04eca083f08d3c24c6ae56` of
https://github.com/SimonRJ/stanley-22. None of the files in that commit
were changed.

## What was run

* `lake build` with Lean 4.19.0 completed without errors.
* Every `#print axioms` report lists `propext`, `Classical.choice` and
  `Quot.sound`, or a subset of them. No report mentions `sorryAx`.
* `lake env lean -s131072 --run Replay.lean modules.txt` replayed all 164 safe
  declarations in the nine modules and printed `PASS`.
* `python3 checks/verify.py` reproduced the coefficient −40.

## What was read by hand

* `Stable.lean`: `SchurPositive` asks for one finite list of partitions with
  nonnegative integer coefficients that matches the chromatic symmetric
  polynomial on every finite alphabet. Both sides are multiplied by the
  Vandermonde determinant (the bialternant formula), and a Schur polynomial
  with more rows than variables counts as zero.
* `Colourings.lean`: `Simple`, `ClawFree` and proper colourings mean what they
  say. The graphs are line graphs: their vertices are edges that are adjacent
  when they share an endpoint.

## A separate recomputation

`independent_check.py` was written from scratch and shares no code with the
project. It reads the two vertex lists from the Lean files, confirms that each
line graph is claw-free, enumerates the proper four-colourings, multiplies by
the Vandermonde determinant and reads off the coefficient of s₍₃,₃,₃,₃₎:

    first graph:  5376 colourings, coefficient −64
    second graph: 7680 colourings, coefficient −40

The counterexamples are due to Jitendra Prajapati (arXiv 2607.26364) and,
independently, Jacob P. Matherne and Alejandro H. Morales (arXiv 2607.21508).
