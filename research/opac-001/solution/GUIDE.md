# OPAC-001 and Ramanujan's Partition Congruences
## Explicit Bijections, Optimal Rank and Crank Cycles, and Formal Verification

Simon Watts · Preprint, version 2 · 24 December 2026 (version 1: 23 December 2026)

**[Read the paper (PDF, 87 pages)](manuscript/main.pdf)** · [Interactive explanation](https://simonrj.github.io/read/opac-001.html) · [Lean viewer](https://simonrj.github.io/lean/#opac-001) · [Problem page and films](https://simonrj.github.io/problems/opac-001.html)

For partitions of 5k + 4 and 7k + 5 the paper constructs explicit permutations that advance Dyson's rank by one modulo 5 and 7. Every orbit has length exactly 5 or 7, and conjugation reverses the permutation. The construction does not assume that the rank classes have equal size.

Mohan Li, Hongshu Lin and Wenston J. T. Zang solved the same problem independently in [arXiv:2612.39290](https://arxiv.org/abs/2612.39290), submitted on 23 December 2026.

This preprint has not been refereed. A single geometric move that works on every diagram, without a signed walk or counting, remains open.

## The main Lean statement

[DirectMain.lean](construction/anc/signed/DirectMain.lean) proves both cases for every k, with only `propext`, `Classical.choice` and `Quot.sound`:

```lean
theorem OPAC5 (k : Nat) : Statement 5 (5*k+4) (turn5 k)
theorem OPAC7 (k : Nat) : Statement 7 (7*k+5) (turn7 k)
```

To check this project alone (about two minutes on two cores, no Mathlib):

```sh
cd construction/anc/signed
lake build
```

## Contents

- manuscript/ holds the paper and its LaTeX source. Run `pdflatex -halt-on-error main.tex` three times.
- construction/ holds the cycles, the boundary rule and the strip rule in Lean 4.37.1.
- optimization/ holds the optimal reflected cycles and their applications in Lean 4.37.1.
- stored-wires/ holds the proof of all 10,423 stored wires with its own readme and logs.
- audit/ and RESIDUAL-RISK.md say what was checked, how, and what was not.
- readback/ holds the exact Lean types and axioms of the listed declarations.
- run-records/ holds build and replay logs. run-records/earlier/ holds dated records whose counts are historical.

`bash verify.sh` is meant to run every check from a fresh extraction with Lean 4.37.1, Python 3.10+ and GNU tools, in about 15 hours on two cores. Its components have each passed separately. It has not yet been run from start to finish as one command.

## Licence and credits

The paper and explanations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and the code under the [MIT licence](LICENSE). Simon Watts directed the research and used ChatGPT, Codex and Claude extensively. The paper describes this assistance.
