# Other-04: block rows at every fixed ratio

Lean 4 proof of Proposition 2 of the OPAC-038 preprint, for every fixed ratio 0 < γ < 1
([problem page](https://simonrj.github.io/problems/other-04.html),
[explained version](https://simonrj.github.io/read/other-04.html), [paper](paper.pdf)).

**What is proved.** Section 2 of the preprint builds a partition λₙ of n from blocks of equal parts, for a
ratio γ and with fixed rounding rules. The proof shows, for those exact rows, that the two constant terms
A and B compare as Proposition 2 says, outside a vanishing share of the columns. It follows that

* the share of negative entries of the row λₙ of the character table tends to 1 − e^(−γ), and the share of zeros to 0;
* the largest share of negative entries in a row has lower limit at least 1 − 1/e.

Every conjugacy class counts once. The proof gives no explicit n.

## Final theorems

| Declaration | Meaning | File |
| --- | --- | --- |
| `Contour.AllRatios.proposition_two` | `OPAC038.Limit.PropositionTwo`, with no hypotheses | `Contour/AllRatios.lean` |
| `OPAC038.Limit.comparison_every_ratio` | the comparison for each admissible family of rows and each 0 < γ < 1 | `Contour/Consequences.lean` |
| `OPAC038.Limit.negative_limit` | the share of negative entries tends to 1 − e^(−γ) | `Contour/Consequences.lean` |
| `OPAC038.Limit.zero_limit` | the share of zeros tends to 0 | `Contour/Consequences.lean` |
| `OPAC038.Limit.maximum_bound` | both lower limits are at least 1 − 1/e | `Contour/Consequences.lean` |

The definitions `PropositionTwo`, `SectionTwo`, `rawShare` and `rawMax` are in the sibling folder
[opac-038](../opac-038/lean), where the implication `Limit.full_consequences` was already proved.

The files in `Contour/` adapt the contour proof of OPAC-038. `Contour/Setup.lean` collects the constants in a class
`Setup`: a ratio γ, a dyadic scale and a real square root. The class is a parameter of the estimates and not an
assumption of the result: `Contour/AllRatios.lean` constructs the instances and no `Setup` occurs in the final theorems.
The columns that are left out are those of Lemma 3 of the preprint and two more sets, whose shares also tend to 0.

## The paper

*Block partitions and negative character values of the symmetric group*, Simon Watts, 31 December 2026 ([PDF](paper.pdf), [TeX source](paper.tex); complete proofs, 26 pages). The TeX source is one
file with the references inside. It compiles with pdfLaTeX and needs no other file. The last section says which statements are checked
in Lean and which are not.

## Check it yourself

Lean 4.19.0 and Mathlib 4.19.0. Keep the folder next to `opac-038`, as in this repository.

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
