import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

/-!
# Expansion in an inner-product dual basis

This is the exact linear-algebra mechanism behind the second formula for the
deleted-simple-root projection in the manuscript.
-/

namespace RootPolytopeProjections

open Module
open scoped BigOperators InnerProductSpace

variable {E ι : Type*}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [Fintype ι]
  [DecidableEq ι]

theorem sum_inner_smul_of_inner_dual_basis
    (b : Basis ι ℝ E) (bdual : ι → E)
    (hdual : ∀ i j : ι, ⟪bdual i, b j⟫_ℝ = if i = j then 1 else 0)
    (x : E) :
    ∑ i, ⟪x, b i⟫_ℝ • bdual i = x := by
  let y : E := (∑ i, ⟪x, b i⟫_ℝ • bdual i) - x
  have hy_inner (j : ι) : ⟪y, b j⟫_ℝ = 0 := by
    change ⟪(∑ i, ⟪x, b i⟫_ℝ • bdual i) - x, b j⟫_ℝ = 0
    rw [inner_sub_left, sum_inner]
    simp [real_inner_smul_left, hdual]
  have hy_self : ⟪y, y⟫_ℝ = 0 := by
    calc
      ⟪y, y⟫_ℝ = ⟪y, ∑ j, (b.repr y j) • b j⟫_ℝ := by rw [b.sum_repr]
      _ = ∑ j, (b.repr y j) * ⟪y, b j⟫_ℝ := by
        rw [inner_sum]
        simp_rw [real_inner_smul_right]
      _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hy_inner]; simp
  have hy_zero : y = 0 := (inner_self_eq_zero).mp hy_self
  exact sub_eq_zero.mp hy_zero

theorem starProjection_eq_sum_inner_smul_of_subspace_dual_basis
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (b : Basis ι ℝ U) (bdual : ι → U)
    (hdual : ∀ i j : ι, ⟪bdual i, b j⟫_ℝ = if i = j then 1 else 0)
    (x : E) :
    U.starProjection x = ∑ i, ⟪x, (b i : E)⟫_ℝ • (bdual i : E) := by
  have hsub := sum_inner_smul_of_inner_dual_basis
    b bdual hdual (U.orthogonalProjectionOnto x)
  have hcoe := congrArg (fun u : U => (u : E)) hsub
  simpa using hcoe.symm

end RootPolytopeProjections
