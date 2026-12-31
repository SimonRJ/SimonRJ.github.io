# Other-03: how negative, or how zero, can a row of the character table be?

Lean 4 proof that both shares can come as close to 1 as we like
([problem page](https://simonrj.github.io/problems/other-03.html),
[explained version](https://simonrj.github.io/read/other-03.html), [paper](paper.pdf)).

Let M₋(n) be the largest share of negative entries in a row of the character table of the symmetric group Sₙ, and
M₀(n) the largest share of zeros. Every conjugacy class counts once. Sam Hopkins asked for the limits on
[MathOverflow](https://mathoverflow.net/questions/420865). The answer is

* M₋(n) → 1, and the value 1 is never reached;
* M₀(n) → 1.

## Final theorems

| Declaration | Meaning | File |
| --- | --- | --- |
| `Hopkins.Standard.negative` | the limit for negative entries, stated with Mathlib’s own notions only | `Hopkins/Standard.lean` |
| `Hopkins.Standard.vanishing` | the limit for zeros, stated in the same way | `Hopkins/Standard.lean` |
| `Hopkins.trace_limit` | M₋(n) → 1, as a maximum over all irreducible complex representations of Sₙ | `Hopkins/ContourPattern.lean` |
| `Hopkins.trace_supremum` | 1 is the least upper bound for n ≥ 1 and it is not reached | `Hopkins/ContourPattern.lean` |
| `Hopkins.trace_exceeds` | M₋(n) > 1 − 1/e for all large n | `Hopkins/ContourPattern.lean` |
| `Hopkins.cluster_sign` | the sign of the values at a cluster of short parts, for both signs and for partitions with any number of colours (`Hopkins/Palette.lean`; one colour is the case of the paper). Other-20 uses it | `Hopkins/ContourPattern.lean` |
| `Hopkins.pattern_estimate` | the estimate for the long parts on which the limit rests | `Hopkins/ContourPattern.lean` |
| `Hopkins.Zeros.maximum_limit` | M₀(n) → 1 | `ZTrace.lean` |

None of them has a hypothesis. To check what is claimed, read the two statements in `Hopkins/Standard.lean`: they use
nothing that is defined in this repository. The maxima M₋(n) and M₀(n) are defined in `Hopkins/Extremum.lean` and `ZTrace.lean` with
Mathlib’s representations, traces and conjugacy classes only. The proof gives no explicit n.

The long parts of the rows come from [other-04](../other-04), which uses [opac-038](../opac-038). The construction with
eight short parts and the study of the random function come from an earlier manuscript, which adapts a draft called
Hopkins-Limit-Review-v6.

## The paper

*Rows of the character table of the symmetric group with almost all entries negative*, Simon Watts, 31 December 2026 ([PDF](paper.pdf), [TeX source](paper.tex); complete proofs, 17 pages). The TeX source is one
file with the references inside. It compiles with pdfLaTeX and needs no other file. The last section says which statements are checked
in Lean and which are not.

## Check it yourself

Lean 4.19.0 and Mathlib 4.19.0. Keep the folder next to `other-04` and `opac-038`, as in this repository.

```sh
lake exe cache get
lake build
lake env lean CheckAll.lean
lake env lean --run CheckReplay.lean modules.txt
```

The last command sends every definition and proof between Mathlib and the final theorems through the Lean kernel again.
Its result is saved in `kernel-replay.txt`, and the axiom report in `axioms.txt`. The final theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.

**Status.** Checked by Lean on 30 December 2026. Paper of 31 December 2026. Not peer reviewed.
