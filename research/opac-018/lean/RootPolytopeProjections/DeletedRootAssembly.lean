import RootPolytopeProjections.DualBasisExpansion
import RootPolytopeProjections.FactorTwoAssembly
import RootPolytopeProjections.OrthogonalNorm

/-!
# Deleted-simple-root analytic assembly

This theorem consumes the literal dual-basis, Cartan-coupling, dual-Gram
nonnegativity, and gauge estimates from the manuscript.  The remaining work
for the root-system endpoint is to derive these hypotheses from a finite
crystallographic root system and to formalize the parabolic reduction.
-/

namespace RootPolytopeProjections

open Module
open scoped BigOperators InnerProductSpace

variable {E ι : Type*}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [Fintype ι]
  [DecidableEq ι]

theorem deletedRoot_factorTwo_of_dualBasis_and_gauge_bound
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (b : Basis ι ℝ U) (bdual : ι → U)
    (α : E) (d r : ℝ) (s : ι → ℝ)
    (hdual : ∀ i j : ι, ⟪bdual i, b j⟫_ℝ = if i = j then 1 else 0)
    (hcoeff : ∀ i : ι, ⟪α, (b i : E)⟫_ℝ = -(d * s i))
    (hcross : ∀ i j : ι, i ≠ j →
      0 ≤ s i * s j * ⟪bdual i, bdual j⟫_ℝ)
    (hαU : α ∉ U)
    (hd : 0 < d)
    (hs : ∀ i, s i = 0 ∨ 1 ≤ s i)
    (hαnorm : ‖α‖ ^ 2 = 2 * d)
    (hr : r ≤ d * ∑ i, s i * ‖bdual i‖ ^ 2) :
    r < 2 := by
  have hexpansion :
      U.starProjection α =
        ∑ i, ⟪α, (b i : E)⟫_ℝ • (bdual i : E) :=
    starProjection_eq_sum_inner_smul_of_subspace_dual_basis
      U b bdual hdual α
  have hnormSum :
      (∑ i, (⟪α, (b i : E)⟫_ℝ) ^ 2 * ‖(bdual i : E)‖ ^ 2) ≤
        ‖∑ i, ⟪α, (b i : E)⟫_ℝ • (bdual i : E)‖ ^ 2 :=
    sum_sq_norm_le_norm_sum_sq_of_pairwise_weighted_inner_nonneg
      (fun i => (bdual i : E)) (fun i => ⟪α, (b i : E)⟫_ℝ)
      (fun i j hij => by
        rw [hcoeff i, hcoeff j]
        calc
          0 ≤ d ^ 2 * (s i * s j * ⟪bdual i, bdual j⟫_ℝ) :=
            mul_nonneg (sq_nonneg d) (hcross i j hij)
          _ = (-(d * s i)) * (-(d * s j)) *
              ⟪(bdual i : E), (bdual j : E)⟫_ℝ := by
            simp only [Submodule.coe_inner]
            ring)
  have hprojLower :
      d ^ 2 * ∑ i, (s i) ^ 2 * ‖bdual i‖ ^ 2 ≤
        ‖U.starProjection α‖ ^ 2 := by
    rw [hexpansion]
    calc
      d ^ 2 * ∑ i, (s i) ^ 2 * ‖bdual i‖ ^ 2 =
          ∑ i, (⟪α, (b i : E)⟫_ℝ) ^ 2 * ‖(bdual i : E)‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff i]
        simp only [Submodule.norm_coe]
        ring
      _ ≤ ‖∑ i, ⟪α, (b i : E)⟫_ℝ • (bdual i : E)‖ ^ 2 := hnormSum
  exact factorTwo_of_projection_norm_lower_data
    U α d r s (fun i => ‖bdual i‖ ^ 2)
    hαU hd hs (fun i => sq_nonneg ‖bdual i‖) hαnorm hprojLower hr

theorem deletedRoot_gauge_le_projection_norm_div_of_dualBasis_and_gauge_bound
    (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (b : Basis ι ℝ U) (bdual : ι → U)
    (α : E) (d r : ℝ) (s : ι → ℝ)
    (hdual : ∀ i j : ι, ⟪bdual i, b j⟫_ℝ = if i = j then 1 else 0)
    (hcoeff : ∀ i : ι, ⟪α, (b i : E)⟫_ℝ = -(d * s i))
    (hcross : ∀ i j : ι, i ≠ j →
      0 ≤ s i * s j * ⟪bdual i, bdual j⟫_ℝ)
    (hd : 0 < d)
    (hs : ∀ i, s i = 0 ∨ 1 ≤ s i)
    (hr : r ≤ d * ∑ i, s i * ‖bdual i‖ ^ 2) :
    r ≤ ‖U.starProjection α‖ ^ 2 / d := by
  have hexpansion :
      U.starProjection α =
        ∑ i, ⟪α, (b i : E)⟫_ℝ • (bdual i : E) :=
    starProjection_eq_sum_inner_smul_of_subspace_dual_basis
      U b bdual hdual α
  have hnormSum :
      (∑ i, (⟪α, (b i : E)⟫_ℝ) ^ 2 * ‖(bdual i : E)‖ ^ 2) ≤
        ‖∑ i, ⟪α, (b i : E)⟫_ℝ • (bdual i : E)‖ ^ 2 :=
    sum_sq_norm_le_norm_sum_sq_of_pairwise_weighted_inner_nonneg
      (fun i => (bdual i : E)) (fun i => ⟪α, (b i : E)⟫_ℝ)
      (fun i j hij => by
        rw [hcoeff i, hcoeff j]
        calc
          0 ≤ d ^ 2 * (s i * s j * ⟪bdual i, bdual j⟫_ℝ) :=
            mul_nonneg (sq_nonneg d) (hcross i j hij)
          _ = (-(d * s i)) * (-(d * s j)) *
              ⟪(bdual i : E), (bdual j : E)⟫_ℝ := by
            simp only [Submodule.coe_inner]
            ring)
  have hprojLower :
      d ^ 2 * ∑ i, (s i) ^ 2 * ‖bdual i‖ ^ 2 ≤
        ‖U.starProjection α‖ ^ 2 := by
    rw [hexpansion]
    calc
      d ^ 2 * ∑ i, (s i) ^ 2 * ‖bdual i‖ ^ 2 =
          ∑ i, (⟪α, (b i : E)⟫_ℝ) ^ 2 * ‖(bdual i : E)‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoeff i]
        simp only [Submodule.norm_coe]
        ring
      _ ≤ ‖∑ i, ⟪α, (b i : E)⟫_ℝ • (bdual i : E)‖ ^ 2 := hnormSum
  have hlinear := weighted_linear_le_quadratic
    d s (fun i => ‖bdual i‖ ^ 2) hd.le hs (fun i => sq_nonneg ‖bdual i‖)
  calc
    r ≤ d * ∑ i, (s i) ^ 2 * ‖bdual i‖ ^ 2 := hr.trans hlinear
    _ = (d ^ 2 * ∑ i, (s i) ^ 2 * ‖bdual i‖ ^ 2) / d := by
      field_simp [hd.ne']
    _ ≤ ‖U.starProjection α‖ ^ 2 / d :=
      (div_le_div_iff_of_pos_right hd).2 hprojLower

end RootPolytopeProjections
