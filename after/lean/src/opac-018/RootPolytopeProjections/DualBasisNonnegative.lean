import Mathlib.LinearAlgebra.BilinearForm.Properties
import RootPolytopeProjections.EuclideanBasis

/-!
# Nonnegative Gram matrix of the dual of an obtuse basis

This is the basis form of inverse-positivity for symmetric positive-definite
Z-matrices.  It replaces component-by-component orthogonality in the main
route and is strictly more general.
-/

namespace RootPolytopeProjections

open Module
open scoped BigOperators InnerProductSpace

variable {ι E : Type*}
  [Fintype ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem inner_dualBasis_nonneg_of_pairwise_inner_nonpos
    (b : Basis ι ℝ E)
    (hobtuse : ∀ i j : ι, i ≠ j → ⟪b i, b j⟫_ℝ ≤ 0)
    (i j : ι) :
    0 ≤ ⟪LinearMap.BilinForm.dualBasis (innerₗ E)
        innerBilinForm_nondegenerate b i,
      LinearMap.BilinForm.dualBasis (innerₗ E)
        innerBilinForm_nondegenerate b j⟫_ℝ := by
  let bd := LinearMap.BilinForm.dualBasis (innerₗ E)
    innerBilinForm_nondegenerate b
  let c : ι → ℝ := fun k => b.repr (bd i) k
  let v : E := ∑ k : ι, min (c k) 0 • b k
  let w : E := ∑ k : ι, max (c k) 0 • b k
  have hdual (a k : ι) : ⟪bd a, b k⟫_ℝ = if k = a then 1 else 0 := by
    exact LinearMap.BilinForm.apply_dualBasis_left
      innerBilinForm_nondegenerate b a k
  have hdual_right (a k : ι) : ⟪b a, bd k⟫_ℝ = if a = k then 1 else 0 := by
    rw [real_inner_comm]
    exact hdual k a
  have hinner_repr (a k : ι) : ⟪bd a, bd k⟫_ℝ = b.repr (bd a) k := by
    calc
      ⟪bd a, bd k⟫_ℝ =
          ⟪∑ l : ι, b.repr (bd a) l • b l, bd k⟫_ℝ := by
        rw [b.sum_repr]
      _ = b.repr (bd a) k := by
        rw [sum_inner]
        simp_rw [real_inner_smul_left, hdual_right]
        rw [Finset.sum_eq_single k]
        · simp
        · intro l hl hlk
          simp [hlk]
        · simp
  by_contra! hnegative
  have hcneg : c j < 0 := by
    change b.repr (bd i) j < 0
    rw [← hinner_repr i j]
    simpa [bd] using hnegative
  have hdecomp : bd i = v + w := by
    change bd i =
      (∑ k : ι, min (c k) 0 • b k) +
        ∑ k : ι, max (c k) 0 • b k
    calc
      bd i = ∑ k : ι, c k • b k := (b.sum_repr (bd i)).symm
      _ = ∑ k : ι, (min (c k) 0 + max (c k) 0) • b k := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [min_add_max]
      _ = (∑ k : ι, min (c k) 0 • b k) +
          ∑ k : ι, max (c k) 0 • b k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [add_smul]
  have hinner_dual_v (a : ι) : ⟪bd a, v⟫_ℝ = min (c a) 0 := by
    change ⟪bd a, ∑ k : ι, min (c k) 0 • b k⟫_ℝ = min (c a) 0
    rw [inner_sum]
    simp_rw [real_inner_smul_right, hdual]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k hk hka
      simp [hka]
    · simp
  have hv_ne : v ≠ 0 := by
    intro hv
    have hj := hinner_dual_v j
    rw [hv, inner_zero_right] at hj
    rw [min_eq_left hcneg.le] at hj
    linarith
  have hcross : 0 ≤ ⟪w, v⟫_ℝ := by
    change 0 ≤ ⟪∑ k : ι, max (c k) 0 • b k,
      ∑ l : ι, min (c l) 0 • b l⟫_ℝ
    rw [sum_inner]
    apply Finset.sum_nonneg
    intro k hk
    rw [inner_sum]
    apply Finset.sum_nonneg
    intro l hl
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hkl : k = l
    · subst l
      by_cases hck : c k ≤ 0
      · rw [max_eq_right hck]
        simp
      · have hck' : 0 ≤ c k := le_of_not_ge hck
        rw [min_eq_right hck']
        simp
    · have hmax : 0 ≤ max (c k) 0 := le_max_right _ _
      have hmin : min (c l) 0 ≤ 0 := min_le_right _ _
      exact mul_nonneg hmax
        (mul_nonneg_of_nonpos_of_nonpos hmin (hobtuse k l hkl))
  have hpositive : 0 < ⟪bd i, v⟫_ℝ := by
    rw [hdecomp, inner_add_left, real_inner_self_eq_norm_sq]
    exact add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (norm_pos_iff.mpr hv_ne)) hcross
  have hnonpos : ⟪bd i, v⟫_ℝ ≤ 0 := by
    rw [hinner_dual_v]
    exact min_le_right _ _
  linarith

end RootPolytopeProjections
