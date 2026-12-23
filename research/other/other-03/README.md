<!-- Written by hand in the style of research/tools/build.py cards (build.py is out of date for the Other problems). -->

# Other-03 · How negative, or how zero, can a row of the character table be?

*How negative, or how zero, can a row of the character table be?* · Other problems · Characters of Sₙ

| | |
| --- | --- |
| Mathematical status | Open · partial (reviewed 20 December 2026) |
| Year posed (earliest) | 2026-12 (MathOverflow comment, 16 December 2026) |
| Year solved/disproved | Open |
| Lean 4 in this project | Planned |
| Introduction | [Problem page](https://simonrj.github.io/#other-03) · [Film](https://simonrj.github.io/problems/videos/other-03-problem.mp4) |
| Original question | [mathoverflow.net](https://mathoverflow.net/questions/420865/row-of-the-character-table-of-symmetric-group-with-most-negative-entries) |

## Status

Sam Hopkins asked, after the OPAC-038 disproof, how large the share of negative entries, and the share of zero entries, in one row of the character table of Sₙ can be as n grows.

* **More than half negative at n = 112.** Watts’s October 2026 preprint ([doi:10.5281/zenodo.23100887](https://doi.org/10.5281/zenodo.23100887)) lists hook rows (n − a, 1^a), a/n ≈ 0.65, that beat the sign row at fifteen values of n from 112 to 134, and none among hooks for n ≤ 111. Recomputed here with [checks/hookrow.cpp](checks/hookrow.cpp): the row (39, 1^73) of S₁₁₂ is negative on 380,871,566 of 761,002,156 classes (50.05%), against 380,498,578 for the sign row, at n = 118 the hook (41, 1^77) wins by 307,370, and at n = 115 the hook (40, 1^75) falls short by 159,190, all exactly as in the preprint. Its sampling up to n = 601 suggests hook rows stay very close to one half.
* **Other preprints by Watts (Zenodo, 2026, not peer reviewed).** Self-conjugate rows never beat the sign row ([doi:10.5281/zenodo.22112094](https://doi.org/10.5281/zenodo.22112094)). Rows close to the sign row never beat it for large n ([doi:10.5281/zenodo.22704516](https://doi.org/10.5281/zenodo.22704516)). Counting negatives only among nonzero entries (Miller’s version), the row (2, 1^(n−2)) beats the sign row for every large n ([doi:10.5281/zenodo.22123664](https://doi.org/10.5281/zenodo.22123664)); [checks/miller_check.py](checks/miller_check.py) confirms this for every n from 27 to 5000, and that it fails at n = 26.
* **Zeros (answered by known results).** A row indexed by a t-core vanishes on every class with a part divisible by t (Murnaghan–Nakayama rule; McSpirit and Ono, Canad. Math. Bull. 66 (2023), Lemma 2.1). Every n has a 4-core (the t-core partition conjecture for t ≥ 4; Granville and Ono, Trans. AMS 348 (1996), with earlier work), and almost every partition of n has a part divisible by 4. So the largest share of zeros in a row tends to 100%.
* **Negatives (open).** Watts’s OPAC-038 preprint ([doi:10.5281/zenodo.25224583](https://doi.org/10.5281/zenodo.25224583), Theorem A, checked in Lean 4) gives rows whose negative share tends to 1 − exp(−16π/(25√6)) ≈ 0.5599. The same preprint shows 1 − 1/e ≈ 0.632 would follow from its Proposition 2, which is not proved. No upper bound below 100% is known to us.

## Work in this folder

Exact counts of negative and zero entries in every row of the character table of Sₙ for every n ≤ 44.

- [checks/rowfrac.cpp](checks/rowfrac.cpp) computes the whole table column by column with the Murnaghan–Nakayama rule (128-bit integers) and counts, for every row, the classes where the character is negative or zero. Build with `g++ -O2 -std=c++17 -pthread -o rowfrac rowfrac.cpp` and run `./rowfrac 30 rows/` (n = 44 takes about 80 seconds on 4 cores).
- [data/maxima_n1-44.tsv](data/maxima_n1-44.tsv): one line per n with n, p(n), negatives in the sign row, most negatives in any row, most zeros in any row, then the number of rows reaching each maximum and the rows themselves (5^2 1 means (5,5,1)).
- [checks/frobenius_check.py](checks/frobenius_check.py) recomputes every row’s counts for n ≤ 8 from the Frobenius formula, a different method; all agree.
- [checks/hookrow.cpp](checks/hookrow.cpp) counts the negative and zero entries of one hook row for any n from the hook generating function (it agrees with the full tables for n ≤ 44); `./hookrow 112 73` takes about a minute.
- [checks/miller_check.py](checks/miller_check.py) compares the sign row and (2, 1^(n−2)) in Miller’s version for n ≤ 5000.
- [checks/zero_cores.py](checks/zero_cores.py) and [data/zero_cores.tsv](data/zero_cores.tsv) check, for every n ≤ 44, that a 4-core exists and that its row is zero on every class with a part divisible by 4.

Findings: for every n ≤ 44 the sign row has the most negative entries (tied with other rows only at n = 3, 4, 5 and 7), so the 56% rows of OPAC-038 only appear for much larger n. The largest share of zeros reaches 97.4% at n = 36, in the staircase row (8,7,…,1).
