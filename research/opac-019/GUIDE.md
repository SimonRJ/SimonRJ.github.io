# OPAC-019: a formula for the projection constant of a root polytope

Paper, Lean 4 proof and a separate calculation
([problem page](https://simonrj.github.io/problems/opac-019.html),
[explained version](https://simonrj.github.io/read/opac-019.html), [paper](paper.pdf), [Hexagon preprint 2701.01469](https://hexagonmath.org/2701.01469v1)).

Let Φ be an irreducible reduced crystallographic root system, P the convex hull of its roots, and U a nonzero subspace spanned by
roots. κ(Φ, U) is the least number κ ≥ 1 such that κ times the convex hull of the roots in U covers the orthogonal projection of P
onto U. κ(Φ) is the largest of these numbers. Sam Hopkins asked in 2019 what these constants mean.

**The preprint is by Simon Watts. Anthropic's Claude found the formula and the proof and wrote the Lean files and the text.
It has not been peer reviewed, and no person has checked the proof yet.** Whether the formula is the interpretation the question asks for
is for others to judge.

## The result

- **One subspace.** κ(Φ, U) is the largest of 1 and the numbers 2 − 2·dist(α, U)²/|α|², where α runs through the long roots
  outside U.
- **The root system.** With a base of simple roots, a long root α, and the fundamental weights ω_s,
  κ(Φ) = max(1, 2 − min_s |α|²/(2|ω_s|²)) = max(1, 2 − min_s (|α|²/|α_s|²)·f(Φ)/f(Φ_s)).
  Here f is the index of connection, the determinant of the Cartan matrix, and Φ_s is the root system without the simple root α_s.

## What Lean has checked

| Declaration | Meaning | File |
| --- | --- | --- |
| `EuclideanRootSystem.kappaSlice_isGreatest` | the formula for one subspace, and that the least factor is attained | `Kappa/Slice.lean` |
| `EuclideanRootSystem.kappaSlice_deletedSubspace` | the constant of the subspace spanned by all simple roots but one, in terms of the weight | `Kappa/Weights.lean` |
| `EuclideanRootSystem.kappa_isGreatest_weights` | the formula for κ(Φ) in terms of the fundamental weights | `Kappa/Weights.lean` |
| `EuclideanRootSystem.kappaSlice_deletedSubspace_index` | the constant of such a subspace in terms of the two indices of connection | `Kappa/Index.lean` |
| `EuclideanRootSystem.kappa_isGreatest_index` | the formula for κ(Φ) in terms of the indices of connection | `Kappa/Index.lean` |

The table of values, the formula for each type and the remark on reducible root systems are not in Lean. `check.py` calculates the
values with exact fractions, and compares them with projections calculated directly from the definition for small root systems.

The upper bound uses the inequality of Alex Chengyu Li's Lean proof of [OPAC-018](../opac-018). Those files are used from their own
folder, unchanged.

## Running the checks

```
lake exe cache get
lake build
lake env lean CheckAll.lean   # lists the axioms of every main theorem
python3 check.py
```

`axioms.txt` has the expected answer: only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.
