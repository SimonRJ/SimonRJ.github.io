import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Squared norm of a finite orthogonal weighted sum

This is the exact Pythagorean identity used after the deleted Dynkin node
separates its neighboring components.
-/

namespace RootPolytopeProjections

open scoped BigOperators InnerProductSpace

variable {E ι : Type*}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [Fintype ι]

theorem norm_sum_smul_sq_of_pairwise_inner_eq_zero
    (v : ι → E) (c : ι → ℝ)
    (horth : ∀ i j : ι, i ≠ j → ⟪v i, v j⟫_ℝ = 0) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, (c i) ^ 2 * ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum]
  simp_rw [real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_eq_single i]
  · simp [pow_two, mul_assoc]
  · intro j hj hji
    rw [horth i j (Ne.symm hji)]
    simp
  · intro hnot
    exact (hnot hi).elim

theorem norm_sum_smul_sq_of_pairwise_weighted_inner_eq_zero
    (v : ι → E) (c : ι → ℝ)
    (horth : ∀ i j : ι, i ≠ j →
      c i * c j * ⟪v i, v j⟫_ℝ = 0) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, (c i) ^ 2 * ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum]
  simp_rw [real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_eq_single i]
  · simp [pow_two, mul_assoc]
  · intro j hj hji
    rw [← mul_assoc, horth i j (Ne.symm hji)]
  · intro hnot
    exact (hnot hi).elim

theorem sum_sq_norm_le_norm_sum_sq_of_pairwise_weighted_inner_nonneg
    (v : ι → E) (c : ι → ℝ)
    (hcross : ∀ i j : ι, i ≠ j →
      0 ≤ c i * c j * ⟪v i, v j⟫_ℝ) :
    (∑ i, (c i) ^ 2 * ‖v i‖ ^ 2) ≤ ‖∑ i, c i • v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_le_sum
  intro i hi
  rw [inner_sum]
  simp_rw [real_inner_smul_left, real_inner_smul_right]
  calc
    (c i) ^ 2 * ‖v i‖ ^ 2 = c i * (c i * ⟪v i, v i⟫_ℝ) := by
      rw [real_inner_self_eq_norm_sq]
      ring
    _ ≤ ∑ j, c i * (c j * ⟪v i, v j⟫_ℝ) := by
      refine Finset.single_le_sum
        (f := fun j => c i * (c j * ⟪v i, v j⟫_ℝ)) ?_
        (Finset.mem_univ i)
      · intro j hj
        by_cases hij : i = j
        · subst j
          rw [real_inner_self_eq_norm_sq]
          rw [← mul_assoc]
          exact mul_nonneg (mul_self_nonneg (c i)) (sq_nonneg ‖v i‖)
        · rw [← mul_assoc]
          exact hcross i j hij

end RootPolytopeProjections
