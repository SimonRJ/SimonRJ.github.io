<!-- Written by hand in the style of research/tools/build.py cards (build.py is out of date for the Other problems). -->

# Other-04 · Do Watts’s block rows reach 1 − 1/e negative?

*Proposition 2 of the OPAC-038 preprint, as a conjecture* · Other problems · Characters of Sₙ

| | |
| --- | --- |
| Mathematical status | Open · partial (reviewed 20 December 2026) |
| Year posed (earliest) | 2026-12 (Zenodo preprint, 15 December 2026) |
| Year solved/disproved | Open |
| Lean 4 in this project | Conditional: the consequences are proved assuming the statement |
| Introduction | [Problem page](https://simonrj.github.io/#other-04) · [Film](https://simonrj.github.io/problems/videos/other-04-problem.mp4) |
| Source | Simon Watts, *A disproof of OPAC-038 by blocks of equal parts*, [doi:10.5281/zenodo.25224583](https://doi.org/10.5281/zenodo.25224583), Proposition 2 |

## Status

For each fixed 0 < γ < 1, Section 2 of the preprint builds rows λₙ = (H₀^N₀, …, H_L^N_L, 1) made of blocks of equal parts and a final singleton, with r = N₀ + … + N_L and r²/s → γ, where s = √n/α and α = π/√6. For a column μ with at least one 1, the Frobenius formula gives 𝒟 χ^λ(μ) = f₁A − B with two constant terms A and B (equations (1) and (2) of the paper). Proposition 2 says that on almost every column A = (1 + o(1))𝓜 and B − r²A = o(√n)𝓜 for some positive 𝓜.

* **If true:** the negative share of λₙ tends to 1 − e^(−γ), zeros vanish, and letting γ → 1 gives rows at least 1 − 1/e ≈ 63.21% negative for every large n (also in Miller’s nonzero version). This would raise the best known lower bound in [Other-03](../other-03/) from 56.0%. Lean proves this implication: `full_consequences` and `maxima_of_approach` in [AllParameters.lean](https://github.com/SimonRJ/lean-proofs/blob/main/opac-038/lean/Proof/AllParameters.lean), with `PropositionTwo` defined in [AllComparison.lean](https://github.com/SimonRJ/lean-proofs/blob/main/opac-038/lean/Proof/AllComparison.lean).
* **Proved:** Theorem A (Lean) proves the same kind of comparison for a related fitted family with r²/√n → 16/25 (γ = 16α/25 ≈ 0.8208, limit ≈ 55.99%). The paper does not identify those rows with the rows of Section 2. Lean also proves `lemma_three` (typical columns) for every γ and that the Section 2 rows exist and are unique.
* **Open:** the paper gives a written “paper argument” for every γ, but its abstract says the 1 − 1/e improvement depends on Proposition 2, and its closing section says the premise of the formal criterion remains open in the full parameter range. Not checked in Lean or by referees. The existing Lean estimate cannot be reused above γ = 129α/200 ≈ 0.827 (`obstruction_realized`, γ = 9/10); this is not a counterexample.

## Work in this folder

- [checks/identity_check.py](checks/identity_check.py) checks 𝒟 χ^λ(μ) = f₁A − B exactly, computing A and B by expanding the Laurent polynomials of (1) and χ by the Murnaghan–Nakayama rule, for every row (H₀^N₀, …, H_L^N_L, 1) with H_L ≥ 2 and every column with f₁ ≥ 1, n ≤ 12: [1,815 cases, all equal](identity_n12.txt).
- [checks/numbers_check.py](checks/numbers_check.py) recomputes the constants (1 − 1/e, 1 − exp(−16π/(25√6)), 129α/200, length constant 4/5), checks P(f₁ ≥ j) = p(n − j)/p(n) by brute force for n = 10, 20, 30, and shows p(n − ⌈xs⌉)/p(n) approaching e^(−x) up to n = 40,000: [output](numbers.txt).

Small rows do not show the pattern yet (A is often zero or negative there); the statement is asymptotic and the paper gives no explicit threshold for n.
