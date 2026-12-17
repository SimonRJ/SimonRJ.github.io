import RowAssembly
import Fives

/-!
Next Lean target: the `five` field of `CoreStep.Factors` (RowAssembly.lean).

The raw row of the cycle type (5^s), shifted left by 2s-1, is exactly
`FiveLocal.kernel s`. A written proof is in independent-checks/REVIEW.md
("A complete proof of the fives input"). `next/FiveEval.lean` evaluates
Lean's own verified counting algorithm (`Valley.groupedRaw`) for s = 2, 3
and agrees with the kernel.

Suggested route: `signed_succ`/`signed_zero` turn `raw n {5}` into
`signedRow`; `groupedRaw_correct` turns that into `groupedExtract`; only the
pairs (5, j) survive because every other cycle length has multiplicity 0;
the label numbers at length 5 are 0, 1, 2, 2, 1, 0; then do the parity case
split from REVIEW.md.

This file is deliberately NOT listed in lakefile.toml, so `lake build`
stays free of `sorry`. Check it with:  lake env lean next/FiveTarget.lean
-/
open CoreStep

theorem fiveTarget (n : ℕ → ℕ) (h : 2 ≤ n 5) :
    move (2*(n 5:ℤ)-1) (raw n {5}) = FiveLocal.kernel (n 5) := by
  sorry
