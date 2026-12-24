import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The linear-to-quadratic step in the root-polytope projection bound

This file formalizes the final arithmetic step of the classification-free
proof.  The variables `s i` are the positive integral Cartan couplings, cast
to the reals, and `h i` are squared norms of dual-basis vectors.
-/

namespace RootPolytopeProjections

open scoped BigOperators

theorem weighted_linear_le_quadratic
    {ι : Type*} [Fintype ι]
    (d : ℝ) (s h : ι → ℝ)
    (hd : 0 ≤ d)
    (hs : ∀ i, s i = 0 ∨ 1 ≤ s i)
    (hh : ∀ i, 0 ≤ h i) :
    d * ∑ i, s i * h i ≤ d * ∑ i, (s i) ^ 2 * h i := by
  have hpoint : ∀ i, s i * h i ≤ (s i) ^ 2 * h i := by
    intro i
    rcases hs i with hzero | hone
    · simp [hzero]
    · have hsq : s i ≤ (s i) ^ 2 := by
        nlinarith [hone]
      exact mul_le_mul_of_nonneg_right hsq (hh i)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hpoint i) hd

theorem weighted_linear_lt_two_of_quadratic
    {ι : Type*} [Fintype ι]
    (d : ℝ) (s h : ι → ℝ)
    (hd : 0 ≤ d)
    (hs : ∀ i, s i = 0 ∨ 1 ≤ s i)
    (hh : ∀ i, 0 ≤ h i)
    (hquadratic : d * ∑ i, (s i) ^ 2 * h i < 2) :
    d * ∑ i, s i * h i < 2 := by
  exact lt_of_le_of_lt
    (weighted_linear_le_quadratic d s h hd hs hh) hquadratic

end RootPolytopeProjections
