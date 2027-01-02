# Combinatorics Library

The source of [simonrj.github.io](https://simonrj.github.io/) and of all the work behind it: papers, Lean 4 proofs, programs, data and films about open problems in combinatorics.

[Overview](https://simonrj.github.io/) · [Problems](https://simonrj.github.io/problems/) · [Lean projects](https://simonrj.github.io/lean/) · [Explained papers](https://simonrj.github.io/read/) · [Guide](https://simonrj.github.io/#guide)

**Every problem has one folder, `research/<problem>/`.** It holds the papers, proofs, programs and data for that problem. The table below leads to each folder. This is the only README in the repository.

## The problems

The library covers 89 problems: 38 from [Open Problems in Algebraic Combinatorics](https://realopacblog.wordpress.com/) (OPAC), 25 from [Richard Stanley’s list](https://math.mit.edu/~rstan/papers/problems.pdf), 20 others and the six conjectures of [Simon’s Six](simons-six/), which are open and have a folder of their own.

<!-- table: written by research/tools/build.py -->
The 83 problems from OPAC, Stanley and other sources: 33 solved · 1 solved, with a gap in the proof · 5 disproved · 1 announced · 4 proof proposed · 23 open with partial results · 16 open. The status, its sources and the review date come from [`problems/register.csv`](problems/register.csv).

### OPAC

| Folder | Question | Status | Lean 4 | On the website | Work here |
| --- | --- | --- | --- | --- | --- |
| [OPAC-001](research/opac-001/) | Ranks and cranks: the missing bijections | Solved | Proof published with replay log | [Page](https://simonrj.github.io/problems/opac-001.html) · [Paper explained](https://simonrj.github.io/read/opac-001.html) · [Lean](https://simonrj.github.io/lean/#opac-001) | Paper, Lean 4.37.1 proof without Mathlib, an earlier Lean 4.19.0 library, programs, certificates and run records |
| [OPAC-002](research/opac-002/) | Stanton’s modified rank is positive | Solved | Planned | [Page](https://simonrj.github.io/problems/opac-002.html) · [Paper explained](https://simonrj.github.io/read/opac-002.html) | Write-up (guide), Python checks with ball arithmetic (python-flint), a C program for the finite check, and run logs |
| [OPAC-003](research/opac-003/) | The crank and a hidden factor | Solved | Planned | [Page](https://simonrj.github.io/problems/opac-003.html) · [Paper explained](https://simonrj.github.io/read/opac-003.html) |  |
| [OPAC-004](research/opac-004/) | A modified crank for 5, 7 and 11 | Solved | Planned | [Page](https://simonrj.github.io/problems/opac-004.html) · [Paper explained](https://simonrj.github.io/read/opac-004.html) |  |
| [OPAC-005](research/opac-005/) | The 5-core crank and the BG-rank | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-005.html) · [Paper explained](https://simonrj.github.io/read/opac-005.html) · [Lean](https://simonrj.github.io/lean/#opac-005) | Lean 4 project (10 modules, ~6,550 lines, Mathlib v4.37.1), guide, axiom check |
| [OPAC-006](research/opac-006/) | Sorting by chip-firing, three at a time | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-006.html) · [Paper explained](https://simonrj.github.io/read/opac-006.html) · [Lean](https://simonrj.github.io/lean/#opac-006) | Lean 4 project (10 modules, Mathlib v4.37.0), guide, axiom check |
| [OPAC-007](research/opac-007/) | Four-chip firing and n ≡ 0 (mod 4) | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-007.html) · [Paper explained](https://simonrj.github.io/read/opac-007.html) · [Lean](https://simonrj.github.io/lean/#opac-007) | Lean 4 project (5 modules, Mathlib v4.37.0), guide, axiom check |
| [OPAC-008](research/opac-008/) | Filtering the cohomology of the Grassmannian | Solved | Planned | [Page](https://simonrj.github.io/problems/opac-008.html) · [Paper explained](https://simonrj.github.io/read/opac-008.html) |  |
| [OPAC-009](research/opac-009/) | The Schur cone: are nested collections extreme? | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-009.html) · [Paper explained](https://simonrj.github.io/read/opac-009.html) · [Lean](https://simonrj.github.io/lean/#opac-009) | Lean 4 project (10 modules, ~6,800 lines, Mathlib v4.37.1), guide, axiom check |
| [OPAC-010](research/opac-010/) | The three-row Schur cone | Open | Planned | [Page](https://simonrj.github.io/problems/opac-010.html) |  |
| [OPAC-011](research/opac-011/) | Counting matrices over Fq with forced zeros | Open · partial | Planned | [Page](https://simonrj.github.io/problems/opac-011.html) |  |
| [OPAC-012](research/opac-012/) | An alternating sum of q-factorials | Solved | External Lean formalisation | [Page](https://simonrj.github.io/problems/opac-012.html) · [Paper explained](https://simonrj.github.io/read/opac-012.html) · [Lean](https://simonrj.github.io/lean/#opac-012) |  |
| [OPAC-013](research/opac-013/) | A cyclic Robinson–Schensted identity | Open | Planned | [Page](https://simonrj.github.io/problems/opac-013.html) |  |
| [OPAC-014](research/opac-014/) | A bijection for cyclic descents | Open | Planned | [Page](https://simonrj.github.io/problems/opac-014.html) |  |
| [OPAC-015](research/opac-015/) | Descents on a conjugacy class, bijectively | Open | Planned | [Page](https://simonrj.github.io/problems/opac-015.html) |  |
| [OPAC-016](research/opac-016/) | Unimodal hooks in higher Lie characters | Open · partial | No complete formalisation listed | [Page](https://simonrj.github.io/problems/opac-016.html) · [Lean](https://simonrj.github.io/lean/#opac-016) |  |
| [OPAC-017](research/opac-017/) | Making cyclic descents on conjugacy classes explicit | Open · partial | Planned | [Page](https://simonrj.github.io/problems/opac-017.html) · [Paper explained](https://simonrj.github.io/read/opac-017.html) |  |
| [OPAC-018](research/opac-018/) | Squashed root polytopes never double | Solved | External source linked with the paper | [Page](https://simonrj.github.io/problems/opac-018.html) · [Paper explained](https://simonrj.github.io/read/opac-018.html) · [Lean](https://simonrj.github.io/lean/#opac-018) | Lean 4 project, guide, licence |
| [OPAC-019](research/opac-019/) | What is the constant κ(Φ)? | Proof proposed | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-019.html) · [Paper explained](https://simonrj.github.io/read/opac-019.html) · [Lean](https://simonrj.github.io/lean/#opac-019) | Paper, Lean 4.32.0-rc1 project, check program |
| [OPAC-020](research/opac-020/) | The restriction problem | Open · partial | Planned | [Page](https://simonrj.github.io/problems/opac-020.html) · [Paper explained](https://simonrj.github.io/read/opac-020.html) |  |
| [OPAC-021](research/opac-021/) | A direct proof of the localized Greene theorem | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-021.html) · [Paper explained](https://simonrj.github.io/read/opac-021.html) · [Lean](https://simonrj.github.io/lean/#opac-021) | Thin Lean 4 project depending on the opac-022 folder (Mathlib v4.37.1), guide, axiom check |
| [OPAC-022](research/opac-022/) | Localized Greene–Kleitman invariants for posets | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-022.html) · [Paper explained](https://simonrj.github.io/read/opac-022.html) · [Lean](https://simonrj.github.io/lean/#opac-022) | Lean 4 project (14 modules, ~8,000 lines, Mathlib v4.37.1), guide, axiom check |
| [OPAC-023](research/opac-023/) | Descent sets for tensor powers | Open | Planned | [Page](https://simonrj.github.io/problems/opac-023.html) |  |
| [OPAC-024](research/opac-024/) | From Pólya to tableaux: the subset | Open | Planned | [Page](https://simonrj.github.io/problems/opac-024.html) |  |
| [OPAC-025](research/opac-025/) | A Schensted correspondence for necklaces | Open | Planned | [Page](https://simonrj.github.io/problems/opac-025.html) |  |
| [OPAC-026](research/opac-026/) | Stanley’s Jack positivity conjecture | Open · partial | Planned | [Page](https://simonrj.github.io/problems/opac-026.html) |  |
| [OPAC-027](research/opac-027/) | Positivity for shifted Jack functions | Open | Planned | [Page](https://simonrj.github.io/problems/opac-027.html) |  |
| [OPAC-028](research/opac-028/) | A tableau formula for shifted Jack coefficients | Open | Planned | [Page](https://simonrj.github.io/problems/opac-028.html) |  |
| [OPAC-029](research/opac-029/) | Swap dinv and area: the shuffle theorem’s symmetry | Open | Planned | [Page](https://simonrj.github.io/problems/opac-029.html) |  |
| [OPAC-030](research/opac-030/) | Combinatorial Macdonald conjugate symmetry | Solved | Planned | [Page](https://simonrj.github.io/problems/opac-030.html) · [Paper explained](https://simonrj.github.io/read/opac-030.html) |  |
| [OPAC-031](research/opac-031/) | Coinvariants in commuting and anticommuting variables | Open · partial | Planned | [Page](https://simonrj.github.io/problems/opac-031.html) · [Paper explained](https://simonrj.github.io/read/opac-031.html) |  |
| [OPAC-032](research/opac-032/) | When are two zonotopal algebras the same? | Open | Planned | [Page](https://simonrj.github.io/problems/opac-032.html) | Study notes, programs, data, Lean plan |
| [OPAC-033](research/opac-033/) | Banff quivers that are not Louise? | Open · partial | Planned | [Page](https://simonrj.github.io/problems/opac-033.html) · [Paper explained](https://simonrj.github.io/read/opac-033.html) |  |
| [OPAC-034](research/opac-034/) | Do sources and sinks suffice for Banff? | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-034.html) · [Paper explained](https://simonrj.github.io/read/opac-034.html) · [Lean](https://simonrj.github.io/lean/#opac-034) | Lean 4 project (7 modules, Mathlib v4.37.0), guide, axiom check |
| [OPAC-035](research/opac-035/) | Are Banff quivers in class P? | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/opac-035.html) · [Paper explained](https://simonrj.github.io/read/opac-035.html) · [Lean](https://simonrj.github.io/lean/#opac-035) | Lean 4 project (one module re-exporting the theorem, Mathlib v4.37.0), guide, axiom check |
| [OPAC-036](research/opac-036/) | Completing type B Bruhat order | Announced | Planned | [Page](https://simonrj.github.io/problems/opac-036.html) |  |
| [OPAC-037](research/opac-037/) | How big is the type B completion? | Open | Planned | [Page](https://simonrj.github.io/problems/opac-037.html) |  |
| [OPAC-038](research/opac-038/) | Which row of the character table is most negative? | Disproved | Proof published with replay log | [Page](https://simonrj.github.io/problems/opac-038.html) · [Paper explained](https://simonrj.github.io/read/opac-038.html) · [Lean](https://simonrj.github.io/lean/#opac-038) | Paper and LaTeX source, Lean 4 project, verification audit, slides and film |

### Stanley

| Folder | Question | Status | Lean 4 | On the website | Work here |
| --- | --- | --- | --- | --- | --- |
| [Stanley-01](research/stanley-01/) | The g-theorem for spheres | Solved | Planned | [Page](https://simonrj.github.io/problems/stanley-01.html) · [Paper explained](https://simonrj.github.io/read/stanley-01.html) |  |
| [Stanley-02](research/stanley-02/) | Toric h-vectors of all polytopes | Solved | Planned | [Page](https://simonrj.github.io/problems/stanley-02.html) · [Paper explained](https://simonrj.github.io/read/stanley-02.html) |  |
| [Stanley-03](research/stanley-03/) | Kalai’s 3ᵈ conjecture | Open · partial | Planned | [Page](https://simonrj.github.io/problems/stanley-03.html) |  |
| [Stanley-04](research/stanley-04/) | The Charney–Davis conjecture | Open · partial | Planned | [Page](https://simonrj.github.io/problems/stanley-04.html) · [Paper explained](https://simonrj.github.io/read/stanley-04.html) |  |
| [Stanley-05](research/stanley-05/) | Decomposing k-fold acyclic complexes | Disproved | Published Lean formalisation of a known counterexample and two smaller new ones | [Page](https://simonrj.github.io/problems/stanley-05.html) · [Paper explained](https://simonrj.github.io/read/stanley-05.html) · [Lean](https://simonrj.github.io/lean/#stanley-05) | Lean 4 project (13 modules, Mathlib), guide, axiom check; search programs with a readable proof in search/GUIDE.md |
| [Stanley-06](research/stanley-06/) | Are Cohen–Macaulay complexes partitionable? | Disproved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/stanley-06.html) · [Paper explained](https://simonrj.github.io/read/stanley-06.html) · [Lean](https://simonrj.github.io/lean/#stanley-06) | Lean 4 project (8 modules, Mathlib v4.37.0), guide, axiom check, certificate generation script |
| [Stanley-07](research/stanley-07/) | Nonnegativity of the cd-index | Solved | Planned | [Page](https://simonrj.github.io/problems/stanley-07.html) · [Paper explained](https://simonrj.github.io/read/stanley-07.html) |  |
| [Stanley-08](research/stanley-08/) | Cubical h-vectors | Open · partial | Planned | [Page](https://simonrj.github.io/problems/stanley-08.html) |  |
| [Stanley-09](research/stanley-09/) | Plethysm coefficients and Foulkes’ conjecture | Open · partial | Planned | [Page](https://simonrj.github.io/problems/stanley-09.html) |  |
| [Stanley-10](research/stanley-10/) | Kronecker coefficients | Open · partial | Planned | [Page](https://simonrj.github.io/problems/stanley-10.html) |  |
| [Stanley-11](research/stanley-11/) | Schubert structure constants | Solved | External source linked with the paper | [Page](https://simonrj.github.io/problems/stanley-11.html) · [Paper explained](https://simonrj.github.io/read/stanley-11.html) · [Lean](https://simonrj.github.io/lean/#stanley-11) |  |
| [Stanley-12](research/stanley-12/) | Row sums of the character table | Proof proposed | External source linked with the paper | [Page](https://simonrj.github.io/problems/stanley-12.html) · [Lean](https://simonrj.github.io/lean/#stanley-12) |  |
| [Stanley-13](research/stanley-13/) | Macdonald positivity | Solved | Planned | [Page](https://simonrj.github.io/problems/stanley-13.html) · [Paper explained](https://simonrj.github.io/read/stanley-13.html) |  |
| [Stanley-14](research/stanley-14/) | LLT polynomials: symmetry and Schur positivity | Solved | Planned | [Page](https://simonrj.github.io/problems/stanley-14.html) · [Paper explained](https://simonrj.github.io/read/stanley-14.html) |  |
| [Stanley-15](research/stanley-15/) | Kazhdan–Lusztig positivity for every Coxeter group | Solved | Planned | [Page](https://simonrj.github.io/problems/stanley-15.html) · [Paper explained](https://simonrj.github.io/read/stanley-15.html) |  |
| [Stanley-16](research/stanley-16/) | What do Kazhdan–Lusztig coefficients count? | Open · partial | Planned | [Page](https://simonrj.github.io/problems/stanley-16.html) |  |
| [Stanley-17](research/stanley-17/) | Monomial immanants of totally nonnegative matrices | Proof proposed | Planned | [Page](https://simonrj.github.io/problems/stanley-17.html) · [Paper explained](https://simonrj.github.io/read/stanley-17.html) |  |
| [Stanley-18](research/stanley-18/) | Immanants of Jacobi–Trudi matrices | Open · partial | Planned | [Page](https://simonrj.github.io/problems/stanley-18.html) · [Paper explained](https://simonrj.github.io/read/stanley-18.html) |  |
| [Stanley-19](research/stanley-19/) | Hecke monomial characters on the Kazhdan–Lusztig basis | Open · partial | Planned | [Page](https://simonrj.github.io/problems/stanley-19.html) · [Paper explained](https://simonrj.github.io/read/stanley-19.html) |  |
| [Stanley-20](research/stanley-20/) | The Neggers–Stanley conjecture | Disproved | Published Lean formalisation of a known counterexample | [Page](https://simonrj.github.io/problems/stanley-20.html) · [Paper explained](https://simonrj.github.io/read/stanley-20.html) · [Lean](https://simonrj.github.io/lean/#stanley-20) | Lean 4 project (one module, Mathlib), guide |
| [Stanley-21](research/stanley-21/) | The Stanley–Stembridge conjecture | Solved | External source linked with the paper | [Page](https://simonrj.github.io/problems/stanley-21.html) · [Paper explained](https://simonrj.github.io/read/stanley-21.html) · [Lean](https://simonrj.github.io/lean/#stanley-21) |  |
| [Stanley-22](research/stanley-22/) | Are claw-free graphs Schur-positive? | Disproved | Published Lean formalisation of known counterexamples | [Page](https://simonrj.github.io/problems/stanley-22.html) · [Paper explained](https://simonrj.github.io/read/stanley-22.html) · [Lean](https://simonrj.github.io/lean/#stanley-22) | Illustrated note, Lean 4 project with kernel replay, independent Python check |
| [Stanley-23](research/stanley-23/) | Real roots of stable set polynomials | Solved | Planned | [Page](https://simonrj.github.io/problems/stanley-23.html) · [Paper explained](https://simonrj.github.io/read/stanley-23.html) |  |
| [Stanley-24](research/stanley-24/) | The monotone column permanent conjecture | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/stanley-24.html) · [Paper explained](https://simonrj.github.io/read/stanley-24.html) · [Lean](https://simonrj.github.io/lean/#stanley-24) | Lean 4 project (4 modules, ~2,100 lines, Mathlib v4.37.1), guide, axiom check |
| [Stanley-25](research/stanley-25/) | Log-concavity for graphs and matroids | Solved | Planned | [Page](https://simonrj.github.io/problems/stanley-25.html) · [Paper explained](https://simonrj.github.io/read/stanley-25.html) |  |

### Other

| Folder | Question | Status | Lean 4 | On the website | Work here |
| --- | --- | --- | --- | --- | --- |
| [Other-01](research/other-01/) | How far apart can two Miura-ori folds be? | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/other-01.html) · [Paper explained](https://simonrj.github.io/read/other-01.html) · [Lean](https://simonrj.github.io/lean/#other-01) | Lean 4 project (10 modules, about 2,100 lines, Lean 4.19.0 and Mathlib v4.19.0), guide, axiom check, checksums |
| [Other-02](research/other-02/) | How many Miura-ori patterns allow exactly 8 flips? | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/other-02.html) · [Paper explained](https://simonrj.github.io/read/other-02.html) · [Lean](https://simonrj.github.io/lean/#other-02) | Lean 4 project (17 modules, about 5,000 lines, Lean 4.19.0 and Mathlib v4.19.0), guide, axiom check, checksums |
| [Other-03](research/other-03/) | How negative, or how zero, can a row of the character table be? | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/other-03.html) · [Paper explained](https://simonrj.github.io/read/other-03.html) · [Lean](https://simonrj.github.io/lean/#other-03) | Paper, Lean 4.19.0 project, checks, data |
| [Other-04](research/other-04/) | Do Watts’ block rows reach 1 − 1/e negative? | Solved | Published Lean formalisation | [Page](https://simonrj.github.io/problems/other-04.html) · [Paper explained](https://simonrj.github.io/read/other-04.html) · [Lean](https://simonrj.github.io/lean/#other-04) | Paper, Lean 4.19.0 project, checks |
| [Other-05](research/other-05/) | The 1/3–2/3 conjecture | Proof proposed | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-05.html) · [Paper explained](https://simonrj.github.io/read/other-05.html) · [Lean](https://simonrj.github.io/lean/#other-05) |  |
| [Other-06](research/other-06/) | The Dittert conjecture | Solved, with a gap in the proof | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-06.html) · [Paper explained](https://simonrj.github.io/read/other-06.html) · [Lean](https://simonrj.github.io/lean/#other-06) |  |
| [Other-07](research/other-07/) | Problems in Latin squares | Open · partial | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-07.html) · [Paper explained](https://simonrj.github.io/read/other-07.html) · [Lean](https://simonrj.github.io/lean/#other-07) |  |
| [Other-08](research/other-08/) | The lonely runner conjecture | Open · partial | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-08.html) · [Paper explained](https://simonrj.github.io/read/other-08.html) · [Lean](https://simonrj.github.io/lean/#other-08) |  |
| [Other-09](research/other-09/) | Shortest superpermutations | Open · partial | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-09.html) · [Paper explained](https://simonrj.github.io/read/other-09.html) · [Lean](https://simonrj.github.io/lean/#other-09) |  |
| [Other-10](research/other-10/) | Map and stamp folding | Open · partial | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-10.html) · [Paper explained](https://simonrj.github.io/read/other-10.html) · [Lean](https://simonrj.github.io/lean/#other-10) |  |
| [Other-11](research/other-11/) | The no-three-in-line problem | Open · partial | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-11.html) · [Paper explained](https://simonrj.github.io/read/other-11.html) · [Lean](https://simonrj.github.io/lean/#other-11) |  |
| [Other-12](research/other-12/) | Rudin’s conjecture on squares in arithmetic progressions | Solved | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-12.html) · [Paper explained](https://simonrj.github.io/read/other-12.html) · [Lean](https://simonrj.github.io/lean/#other-12) |  |
| [Other-13](research/other-13/) | The Erdős–Rado sunflower conjecture | Solved | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-13.html) · [Paper explained](https://simonrj.github.io/read/other-13.html) · [Lean](https://simonrj.github.io/lean/#other-13) |  |
| [Other-14](research/other-14/) | Frankl’s union-closed sets conjecture | Open · partial | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-14.html) · [Paper explained](https://simonrj.github.io/read/other-14.html) · [Lean](https://simonrj.github.io/lean/#other-14) |  |
| [Other-15](research/other-15/) | Property B and the smallest non-colourable families | Open | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-15.html) · [Paper explained](https://simonrj.github.io/read/other-15.html) · [Lean](https://simonrj.github.io/lean/#other-15) |  |
| [Other-16](research/other-16/) | Dedekind numbers | Open | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-16.html) · [Paper explained](https://simonrj.github.io/read/other-16.html) · [Lean](https://simonrj.github.io/lean/#other-16) |  |
| [Other-17](research/other-17/) | Ramsey numbers and their growth | Open | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-17.html) · [Paper explained](https://simonrj.github.io/read/other-17.html) · [Lean](https://simonrj.github.io/lean/#other-17) |  |
| [Other-18](research/other-18/) | Van der Waerden numbers | Open · partial | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-18.html) · [Paper explained](https://simonrj.github.io/read/other-18.html) · [Lean](https://simonrj.github.io/lean/#other-18) |  |
| [Other-19](research/other-19/) | Counting self-avoiding walks | Open | External source linked with the paper | [Page](https://simonrj.github.io/problems/other-19.html) · [Paper explained](https://simonrj.github.io/read/other-19.html) · [Lean](https://simonrj.github.io/lean/#other-19) |  |
| [Other-20](research/other-20/) | Which mixes of plus, zero and minus can a character table have? | Open · partial | Partial Lean formalisation | [Page](https://simonrj.github.io/problems/other-20.html) · [Paper explained](https://simonrj.github.io/read/other-20.html) · [Lean](https://simonrj.github.io/lean/#other-20) | Paper, Lean 4.19.0 project |
<!-- end of table -->

The status describes the question as it is worded on its page. A proposed or announced proof is labelled as such and does not count as a solution. A conditional Lean theorem is not a Lean proof of the problem.

## Inside a problem’s folder

* `ABOUT.md`: the problem, its status with sources, and links to its page, films and explained paper. It is written by a script, so do not edit it by hand.
* `GUIDE.md`: the notes that came with the project. Start here when it exists. Older files, the papers and the logs call it `README.md`.
* The project itself: Lean files, papers, programs, data and logs.

The website’s own pages, films and pictures are in `problems/`, `read/`, `lean/`, `assets/`, `publications/` and `opac-038/`, because the addresses of the website depend on those places. Each `ABOUT.md` lists the sources of its web pages. The scripts that build the site are in [`research/tools/`](research/tools/), and [MAINTENANCE.md](research/MAINTENANCE.md) explains how to run them.

## Building a Lean proof

Each project has its own `lean-toolchain`, `lakefile` and `lake-manifest.json`, so it builds with the Lean and Mathlib versions it was written for. Install [elan](https://github.com/leanprover/elan) and git, then:

```sh
git clone --filter=blob:none --sparse https://github.com/SimonRJ/simonrj.github.io.git
cd simonrj.github.io
git sparse-checkout set research
cd research/opac-005               # the folder with the lakefile
lake exe cache get                 # ready-made Mathlib, where the project uses it
lake build
lake env lean AxiomCheck.lean      # the axioms behind each main theorem
```

* The lakefile of opac-038, other-01, other-02 and stanley-22 is in `lean/`, that of stanley-05 and stanley-20 in `project/`, and that of the finished OPAC-001 proof in `solution/construction/anc/signed/`.
* The axiom check is `CheckAll.lean` in opac-038, stanley-05 and other-01 to other-20, `Build.lean` in stanley-22 (run it with `lake env lean -s131072 Build.lean`), `Stanley20.lean` in stanley-20 and `EntryPoints.lean` in OPAC-001.
* Some projects use their neighbours: opac-021 uses opac-022, opac-035 uses opac-034, other-04 uses opac-038, other-03 uses other-04, and other-20 uses other-03. Keep the folders side by side.

Every main theorem of these projects depends only on Lean’s three standard axioms: `propext`, `Classical.choice` and `Quot.sound`. GitHub builds each project when its Lean files change and checks this: see [lean.yml](.github/workflows/lean.yml), and [opac-001.yml](.github/workflows/opac-001.yml) for the large first library of OPAC-001.

## Older repositories

Until the end of 2026 this work was spread over `lean-proofs`, `opac-001`, `opac-038`, `other-01`, `other-02` and `stanley-22`. All their files and their full history are here now. An old commit keeps its number: replace the name of the old repository with `simonrj.github.io` in a link to a commit, and it works.

## Licences and credits

© 2026 Simon Watts. His papers, slides and explanations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). His Lean code and build scripts are under the [MIT licence](research/LICENSE-lean-code.txt). Work by other people keeps its own terms: see the licence in each folder and [Rights and credits](https://simonrj.github.io/rights/). A licence does not say that a proof has been checked.

The fonts [DM Sans](assets/fonts/DMSans-OFL.txt), [Fraunces](assets/fonts/Fraunces-OFL.txt), [Bricolage Grotesque](assets/fonts/BricolageGrotesque-OFL.txt), [Inter](assets/fonts/Inter-OFL.txt) and [JetBrains Mono](assets/fonts/JetBrainsMono-OFL.txt) come with their own licences.
