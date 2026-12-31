# Other-02 in Lean 4: the degree-eight case of Gupta's degree bound

This folder is a complete Lean 4 proof of the main theorem of

> Simon Watts, *The degree-eight case of the Miura-ori flip-graph degree bound*, Zenodo preprint (2026), [doi:10.5281/zenodo.22073084](https://doi.org/10.5281/zenodo.22073084).

The problem was posed by Gupta ([arXiv 2607.05567](https://arxiv.org/abs/2607.05567)). It is Other-02 on [simonrj.github.io](https://simonrj.github.io/#other-02).

The proof uses Lean 4.19.0 and Mathlib v4.19.0. It contains no `sorry`, no `admit` and no new axioms, and it does not use `native_decide`. Every main theorem depends only on Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## In short

This is a **full** verification. The main theorem, `Miura8.degree_eight`, has no premises.

Until 30 December 2026 it was conditional: it was proved from two lists of inputs, `GuptaInputs` (results quoted from Gupta, and the paper's own Theorem 3.1) and `TransferTables` (two tables of computer counts). Both lists are now proved, as `Miura8.guptaInputs` and `Miura8.transferTables`. The definitions and the statements have not changed.

## The definitions

All counts are defined directly in Lean (`Other02/Defs.lean`, `Other02/Main.lean`).

* A height function on the m × n grid changes by exactly 1 along every grid edge and is 0 at the corner (0, 0).
* N_{(a,b)}(m, n) (`Nsplit`) is the number of height functions with exactly a strict local minima and b strict local maxima.
* E_d(m, n) (`Ecount`) is the number of height functions with exactly d strict local extrema. E₈ is `E8`.
* R_{(a,b)} (`R`) is the remainder N_{(a,b)} − 2f_{(a,b)}(n) − 2f_{(a,b)}(m) of the paper's equation (5), and A₈ (`A8`) is E₈ − 4·C(m−2, 6) − 4·C(n−2, 6), its equation (10).
* The polynomial p̂₈ (`p8hat`), Table 1 (`table1`), Table 2 (`table2`) and the Appendix A coefficients (`a8c`) are typed in from the paper.

In Gupta's model a flat-folded Miura-ori pattern is a height function, and each strict local extremum is one possible flip. The theorems here are about height functions. The step from paper folding to height functions is part of the model and is not formalised.

## What is proved

None of these has a premise.

| Paper | Lean name | What it says |
| --- | --- | --- |
| Theorem 1.1 | `Miura8.degree_eight` | For each split a + b = 8 with 1 ≤ a ≤ b: on m, n ≥ 7 the remainder R_{(a,b)} is a Mathlib `MvPolynomial` of total degree ≤ 5; and for each fixed m (or n) from 2 to 6 it is a `Polynomial` of degree ≤ 5 in the other variable on that variable ≥ 7. |
| Proposition 6.1 | `Miura8.E8_formula` | E₈(m, n) = p̂₈(m, n) for all m, n ≥ 7. |
| Propositions 6.1 and 7.1 | `Miura8.aggregate_eight` | The same, and A₈ equals the Appendix A polynomial on m, n ≥ 7, which has total degree exactly 5 with leading coefficient 2/15 on m⁵. |
| Theorem 3.1 | `Miura8.Nsplit_high`, `Nsplit_row`, `Nsplit_col` | Each N_{(a,b)} with a + b = 8 is a polynomial of degree ≤ 6 in each variable on m, n ≥ 7, and in one variable (from 7 on) when the other is fixed. |
| Gupta, Theorem 8.9 at d = 8 | `Miura8.E8_symm_poly` | On m, n ≥ 7, E₈ is a symmetric polynomial of degree ≤ 6 in each variable. |
| Gupta, Lemmas 6.2 and 6.3 at d = 8 | `Miura8.R_nonneg_all` | Every remainder R_{(a,b)} is ≥ 0 for m, n ≥ 2. |
| Lemma 4.1, stronger | `Miura8.Ecount_growth` | For every d ≥ 2, E_d(m, n) ≤ C·(m + n)^(d−2). The paper needs only exponent 11 for d = 8; this gives 6. |
| Tables 1 and 2 | `Miura8.transferTables` | Every entry of both tables. |
| Equation (1) at d = 8 | `Miura8.Ecount_eight` | E₈ = 2N_{(1,7)} + 2N_{(2,6)} + 2N_{(3,5)} + N_{(4,4)}. |
| Transposition symmetry | `Miura8.Ecount_comm` | E_d(m, n) = E_d(n, m). |
| Lemma 5.1 | `Miura8.six_row_unique` | A symmetric polynomial of degree ≤ 6 in each variable, with no m⁶n⁶ term, that vanishes on the 6 × 7 block 7 ≤ m ≤ 12, 7 ≤ n ≤ 13 is zero. |
| Lemma 7.2 | `Miura8.bivariate_low_degree`, `Miura8.univariate_low_degree` | A polynomial of degree ≤ 6 in each variable that grows no faster than (m + n)⁵ has no terms of total degree above 5; the one-variable version too. |

## How the inputs are proved

The paper's own argument is kept as it was. Its inputs are proved by a route that does not follow Gupta's Lemmas 8.1 to 8.8.

1. **Read the grid row by row** (`Transfer`, `Model`). A state is a row together with the vertical steps into it. Adding a row completes some minima and maxima of the current row.
2. **Rows without an extremum** (`Transfer`, `PolyCount`). If a middle row has no strict extremum, the vertical steps above and below it are all equal, so the row only repeats the state. All other rows use up at least one of the eight extrema. Induction on the extrema that are left shows that the counts are polynomials in the number of rows, of degree ≤ 6, from 7 rows on. Transposing gives the same for columns, and interpolation gives a polynomial in both.
3. **Growth** (`Growth`). Give each extremum the weight 1/N. Summed over all next rows, the weight of the extrema that are complete or still open grows by at most a constant factor, and it gains a factor 1/N when a repeating state is left. This gives the bound (m + n)^(d−2).
4. **Sixteen counts** (`Tree`, `Tables…`, `Sixteen`). A symmetric polynomial of total degree ≤ 6 is fixed by its values at sixteen grids, the largest being 7 × 13, 8 × 12, 9 × 11 and 10 × 10. A counting program is proved correct in Lean, and Lean's kernel runs it to get these values. The other entries of Table 1 follow from the polynomial. Table 2 is counted directly.
5. **Nonnegative remainders** (`Inputs`). For the split 4 + 4, the height functions r(j) ± i and r(i) ± j, with four minima and four maxima in r, are counted and shown to be different.

`Other02/Oracle.lean` contains ordinary, unverified code that writes down the intermediate tables of the counting program. Nothing depends on it being right: each table is compared by the kernel with one step of the verified program, and a wrong table would be rejected.

## Files

| File | Contents |
| --- | --- |
| `lean/Other02/Defs.lean` | Height functions, strict extrema, N_{(a,b)}, E_d, equation (1) and transposition |
| `lean/Other02/PolyLemmas.lean` | Coefficient polynomials, Vandermonde-type uniqueness and growth lemmas (Lemma 7.2) |
| `lean/Other02/Main.lean` | The data from the paper, the two lists of inputs, Lemma 5.1, and the paper's argument from the inputs |
| `lean/Other02/Transfer.lean`, `Model.lean` | The row-by-row scheme, and the proof that it counts height functions |
| `lean/Other02/PolyCount.lean`, `Growth.lean` | Eventual polynomiality, and the growth bound |
| `lean/Other02/Inputs.lean` | Theorem 3.1, Gupta's Theorem 8.9 at d = 8, growth and nonnegativity |
| `lean/Other02/Tree.lean`, `Oracle.lean` | The counting program with its correctness proof, and the code that writes down its tables |
| `lean/Other02/Tables*.lean` | The kernel runs |
| `lean/Other02/Sixteen.lean` | Sixteen values fix the polynomial |
| `lean/Other02/Final.lean` | `guptaInputs`, `transferTables` and the theorems without premises |
| `lean/CheckAll.lean` | Prints each main statement and its axioms |
| `lean/axioms.txt` | Output of `CheckAll.lean` from a clean build |
| `SHA256SUMS` | Checksums of the Lean sources and `axioms.txt` |

## How to check it

You need [elan](https://github.com/leanprover/elan) and about 8 GB of memory. From a fresh clone:

```
cd lean
lake exe cache get
lake build
lake env lean CheckAll.lean
```

`lake build` should end with `Build completed successfully.` Most of the time goes into the kernel runs in `Tables*.lean`: they took about six minutes on a four-core machine. The last command prints every main theorem and the line `depends on axioms: [propext, Classical.choice, Quot.sound]` for each, matching `lean/axioms.txt`. To check that no proof is skipped, run `grep -rnE "sorry|admit|^axiom|native_decide" lean/Other02` and expect no output.

## Provenance

The Lean code was written with AI assistance for Simon Watts in December 2026 and checked by the Lean kernel. The kernel check is the guarantee, not the author.

## Licence

The code is under the MIT licence (see `LICENSE`). The paper is on Zenodo under its own licence.
