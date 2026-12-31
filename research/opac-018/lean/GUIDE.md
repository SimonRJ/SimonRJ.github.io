# Lean 4 formalization

This archive contains the Lean 4 formalization accompanying
*A Classification-Free Proof of the Root-Polytope Projection Theorem* by
Alex Chengyu Li.

The publication endpoint is

`RootPolytopeProjections.EuclideanRootSystem.publication_root_polytope_projection_lt_two`.

It states the full theorem for every finite reduced crystallographic Euclidean
root system and every nonzero root-spanned subspace.  The formal subsystem is
the literal subtype of ambient roots lying in the subspace, and the conclusion
is the projected-convex-hull containment from the paper.

## Environment

- Lean: `v4.32.0-rc1`
- Mathlib commit: `6f6d267d6dab648062ec50502204cf512cd7274f`

## Verification

From the archive root, run:

```powershell
lake build RootPolytopeProjections.AxiomAudit
lake env lean --trust=0 RootPolytopeProjections/AxiomAudit.lean
```

The final endpoint depends on `propext`, `Classical.choice`, and `Quot.sound`,
the standard foundational dependencies inherited from Lean and Mathlib.  It
uses no project-defined axiom.
