# Explicit rank cycles and optimal reflected cycles
## Rebuild and mathematical review · 22 December 2026

**Private review copies.** The two executable optimality endpoints are proved. An independent human referee has not reviewed these copies. The work here combines kernel replay, a comparison of selected statements with the manuscripts, and independent computational tests. The evidence does not establish that every informal mathematical assertion has a Lean counterpart.

### What changed in the proof

For the second paper, start with anc/alignment/EndToEnd.lean. The executable is OPAC.Engine.execute. The two directions must give the forward and inverse outputs of the same permutation on actual partitions. Read the expanded predicates Realizes, Laws, Attains and Lower in audit/alignment-statements.txt.

* rankEndToEnd covers N = 5k + 4 and 7k + 5 for k ≥ 0.
* crankEndToEnd covers N = 5k + 4, 7k + 5 and 11k + 6 for k ≥ 1. The initial cases are outside this executable theorem.
* The input path census and fixed-object count equal the partition census and fixed count. The progression theorems supply the quotient and feasibility hypotheses of the earlier conditional runtime result.
* The two address identities, copy indexing and reflection at zero identify the actual map, including inverse, reversal and exact period. A proof of residue change alone would leave these conclusions open.
* Summing signed jumps gives L − U = |X|/p for jumps 1−p and 1+p counted by L and U. The variation is 2(p−1)L. Each large upward jump determines a distinct exceptional copy. Comparing the resulting upper bound with Lower gives simultaneous optimality, with the exception count minimized under the spread cap. The spread and maximum jump are p+1 for these progressions.
* The exact charge bound expands to a polynomial of degree 11 with leading coefficient 18. Its definition and equality are in the readback. This concerns charged operations in the ordered Lean evaluator. Wall time, bit complexity and equivalence to the rounded Python implementation are separate questions.

### Clean build

Lean 4.37.1 and the standard library were used with no inherited project objects. The 401 parallel partition modules were followed by LocalWitness. The initial FirstWires replay was killed during concurrent work. The retry succeeded and the log retains both events. The other strip groups have separate replay logs. The source check on 652 Lean files excluded sorry, sorryAx, admit and native_decide. The declaration check rejects project axioms and dependencies outside propext, Classical.choice and Quot.sound.

| Group | Modules | Declarations | Theorem constants |
|---|---:|---:|---:|
| signed | 62 | 3393 | 2363 |
| grid | 68 | 3419 | 2553 |
| strip | 35 | 1428 | 930 |
| optimal | 33 | 2341 | 1769 |
| partition | 402 | 19401 | 15266 |
| codecs | 8 | 408 | 282 |
| engine | 9 | 450 | 295 |
| alignment | 21 | 469 | 425 |
| Total | 638 | 31309 | 23883 |

These are module instances and include generated constants and shared material. Drivers are counted separately. The two claims.tsv files contain 290 links for 40 labelled items. The readbacks check that the named declarations exist, with their printed types and dependencies. A reference can point to a supporting lemma. Matching an identifier does not prove that its statement entails every sentence beside it.

### Independent checks

In the first paper, SignedNine evaluates the actual signed orbit. realMoments (file RealCuts.lean) uses cuts and powers defined via rational roots. The real-power convention must be read as defined in the paper. The strip implementation was checked independently on 175,961 diagrams. Run python3 audit/geometry_check.py anc from the first root. The series digit lemma, binary truncation and all six finite polynomial evaluations were checked in Lean. A second integer convolution without packed digits agreed with every numerator and denominator. Run python3 audit/series_check.py.

The kernel checks the recorded networks, the six contraction rounds and all eighteen sets of reported access statistics. A separate Lean evaluation from the wires matched each recorded summary including ties and maximum multiplicities. From anc use LEAN_PATH=.:signed lean -s262144 --stdin < ../audit/Recalculate.lean.txt > ../audit/recalculated.log and then run python3 reconcile.py from audit. This evaluation is a test. The recorded wire maps and per-query observations are data. There is no general kernel certificate here identifying all stored wires with the signed construction and every measured count with a trace of that construction. Likewise a finite coefficient computation alone does not establish the full combinatorial generating-series interpretation.

For the second paper, audit/exhaustive.py enumerates weight profiles for p = 3, 5, 7 with one to three orbits and weights from −p−1 to p+1. Fixing the zero-residue row labels the orbits. Reflection pairs its opposite entries and has every permitted fixed count at weight zero. Permute each positive residue column independently. Reflection determines the negative columns. This enumerates actions up to indistinguishable equal-weight entries. Of 885 profiles, 99 passed the capacity test. In all 6,501 assignments the variation lower bound held. In each profile feasibility and simultaneous attainment agreed with the theorem. This finite regression is independent of the coefficient-based construction.

### Publication decision

Both TeX-only source bundles with vector figures were rebuilt in clean directories. Their extracted text matched the corresponding review PDFs. The literature search record under audit/prior-search.tsv in the second archive includes candidate results and false positives. It cannot establish priority. Full statement-by-statement equivalence, the recorded data links above and a separate expert review remain outstanding. No public release, DOI reservation or claim of established novelty is made. Reserve both version DOIs before inserting reciprocal citations and rebuilding the final files.
