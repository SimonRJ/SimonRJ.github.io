# OPAC-016 v16: independent checks and what is still open

Written 17 December 2026 for Simon Watts. These checks were done separately from the v16 archive, and nothing in the archive was changed.

## Summary

The v16 archive does **not** contain a nearly finished proof. The final Lean theorem, `CoreStep.allTypesBlocks`, is an implication. It says that `Valley.Problem` (the real descent-set question) follows from four inputs. Lean does not prove any of the four, and together they hold almost all of the hard mathematics:

| Input | What it needs | Where the written argument is | Size of the Lean job |
| --- | --- | --- | --- |
| `BlockConditions` | Normal-approximation error bounds (A)–(C), single-block moment bounds and the midpoint inequality for the real raw rows, for every core | Core, Dense, Sparse, Far, Moments and Midpoint notes (about 45 pages) | Very large. It needs explicit Fourier analysis with numeric constants. |
| `Singles16` | Unimodality of every single eligible block `(r^s)` with r ≥ 17, s ≥ 41 and rs > 6144 | Parts XIII–XIV and their companions | Very large. It is analytic and covers every r and s. |
| `small` | Every partition with no core block, of any weight | Parts I–XV | Very large. It is the whole earlier reduction. |
| `Factors` | Log-concavity of the ordinary raw rows, the fives kernel, and the ordered odd-block product bounds | Parts III, XV and the odd-products note | Medium to large. The fives part is small (see below). |

These parts can't be "finished off" in one session. Turning them into Lean is a project of many weeks.

There is a second, more important point. Parts I–XVI are about 300 pages of AI-written mathematics, and none of it has had expert human review. Each note calls itself a proposal that needs review. Until a specialist checks the analytic notes, the result should be described as an unreviewed candidate argument, not a solution.

## What I checked independently

1. **Coefficient model against direct counting.** `model.py` is a new implementation of the product formula on page 2. I compared it with brute-force enumeration of every permutation for n ≤ 9, covering all 96 cycle types, and every row matched.
2. **Exhaustive small cases.** `allparts.py` checks all 66,272 partitions of n ≤ 34 and finds that every hook row is unimodal. Earlier parts report a similar search up to size 160 that also found none.
3. **Rerun of the shipped certificate scripts.** I reran `crosscheck.py`, `finish.py`, `tail/verify.py`, `joint/check.py`, `joint/large.py`, `joint/far.py`, `dense/dense.py`, `sparse/verify.py` and `mult/check.py` from a fresh copy. All nine logs matched the shipped logs byte for byte. I did not rerun `mid/mid.cpp` (9.2 million big-integer comparisons, about 11 CPU-hours according to its own log), `insert/` or `ends/`.
4. **Central estimates on extreme blocks.** `central.py` computes the real rows in floating point for the smallest dense core `(17^362)` and for the sparse core `(40^154)`. It measures the three errors bounded in the Core note:

   | Block | σ²/τ² | Error of τU (bound 0.0077) | Error of τ²ΔH (bound 0.018) | Error of τ³Δ²H (bound 0.05) | (C) ratio (needs ≤ 1) |
   | --- | --- | --- | --- | --- | --- |
   | (17^362) | 0.99972 | 0.00005 | 0.00009 | 0.00017 | 0.478 |
   | (40^154) | 1.00000 | 0.00002 | 0.00001 | 0.00005 | 0.475 |

   The claimed bounds hold with large margins in these cases. This is a sanity check, not a proof.
5. **Reading the central reduction (PDF pages 5–11).** I followed the split of the first difference, the choice of D and c, the derivation of (3) and (4), the mixture-of-uniforms step, the definitions of F and G, and the reduction of the certificate to the endpoints m = ±0.11. I found no logical or arithmetic error. I did **not** audit the Dense, Sparse, Far, Moments, Midpoint and Odd-product notes line by line, or the earlier Parts I–XV.
6. **Lean rebuild.** I installed Lean 4.19.0, built mathlib v4.19.0 from source and built all 135 modules. The build finished with no errors, warnings or `sorry`. The 575 axiom reports match the shipped `lean.log` exactly, and the sources contain no `axiom` declarations, `native_decide` or `implemented_by`. So the conditional implication really is checked by Lean. Its four hypotheses are not.

## A complete proof of the fives input (`Factors.five`)

`checks.py` confirms this for s = 2 to 25. Here is a short proof that works for every s ≥ 2.

Because F₅(x) = x + 2x² + 2x³ + x⁴, the raw row is

E₅,ₛ = [yˢ] (1+yx)(1+yx³)² (1−yx²)⁻² (1−yx⁴)⁻¹.

A selection uses a ∈ {0,1} copies of the degree-1 label and b ∈ {0,1,2} degree-3 labels, with weight C(2,b). It uses c ≥ 0 copies from the two degree-2 labels, with weight c+1, and e ≥ 0 copies of the degree-4 label. These satisfy a+b+c+e = s, so the degree is k = 2s + (b−a) + 2e. Put x = k − 2s + 1.

- If x = 2q+1 is odd, the possible pairs are (a,b) = (0,0), (1,1) and (0,2). Their contributions are (s−q+1), 2(s−q−1) and (s−q), which sum to 4s+1−2x when 1 ≤ q ≤ s−2. The end cases give 3s−1 at x = 1, then 3 at x = 2s−1 and 1 at x = 2s+1.
- If x = 2q is even, the possible pairs are (a,b) = (1,0), (0,1) and (1,2). Their contributions are (s−q), 2(s−q+1) and (s−q−1), which sum to 4s+1−2x when 1 ≤ q ≤ s−2. The end cases give s at x = 0, then 5 at x = 2s−2 and 2 at x = 2s.

This is exactly `FiveLocal.kernel s` evaluated at k − (2s−1). So the five-cycle raw row is the kernel with t = s and shift b = 2s−1. Proving this in Lean takes two steps: count `Assignment` for the type 5ˢ (the necklace counts for length 5 are 1, 2, 2, 1), then do the case split above. It is the most practical next Lean target. On its own it doesn't close `Factors`.

## Not in these files

The newer work in the screenshots is missing: the shorter route for partitions without large blocks, and the Lean proof that the combined theorem no longer assumes unimodality for those partitions. If those files can be exported from that chat, they should be merged before anything else.

## Files

- `model.py`: the coefficient model and the brute-force comparison
- `allparts.py`, `allparts.out`: the exhaustive unimodality check
- `central.py`: the numerical check of the central estimates
- `checks.py`: the (13²) example and the fives kernel identity
- `replay-logs/`: the nine rerun logs
- `lean-rebuild.txt`: the result of the Lean rebuild
