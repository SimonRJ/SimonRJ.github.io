import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing low powers of traces in Section 11

The real variable x is the modulus of an actual power sum and C is the
positive modulus on the reference list. No logarithm of x is needed.
The exterior comparison for the majorant itself is a separate estimate.
-/

namespace Hopkins

/-- The estimate in the scaled variable. The tangent inequality for the
exponential also works when y vanishes and the remaining power is zero. -/
theorem scaled_depletion {y : ℝ} (hy : 0 ≤ y) {b j : ℕ} (hj : j ≤ b) :
    y ^ (b - j) ≤ Real.exp ((j : ℝ) / 2) *
      Real.exp ((b : ℝ) * ((y ^ 2 - 1) / 2)) := by
  have hy' : y ≤ Real.exp ((y ^ 2 - 1) / 2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [sq_nonneg (y - 1)]
  refine (pow_le_pow_left₀ hy hy' (b - j)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hj]
  have h : 0 ≤ (j : ℝ) * y ^ 2 := by positivity
  linarith

/-- A single factor of the quadratic majorant. -/
noncomputable def lowMajorant (x C : ℝ) (b : ℕ) : ℝ :=
  C ^ b * Real.exp ((b : ℝ) * (x ^ 2 - C ^ 2) / (2 * C ^ 2))

/-- Removing j powers does not require division by x. -/
theorem low_depletion {x C : ℝ} (hx : 0 ≤ x) (hC : 0 < C)
    {b j : ℕ} (hj : j ≤ b) :
    x ^ (b - j) ≤ Real.exp ((j : ℝ) / 2) * C ^ (-(j : ℤ)) * lowMajorant x C b := by
  have hq : (b : ℝ) * (((x / C) ^ 2 - 1) / 2) =
      (b : ℝ) * (x ^ 2 - C ^ 2) / (2 * C ^ 2) := by
    rw [div_pow, div_sub_one (pow_ne_zero 2 hC.ne'), div_div, mul_comm (C ^ 2), mul_div_assoc]
  have hs := mul_le_mul_of_nonneg_right (scaled_depletion (div_nonneg hx hC.le) hj)
    (pow_nonneg hC.le (b - j))
  rw [← mul_pow, div_mul_cancel₀ _ hC.ne', hq, pow_sub₀ C hC.ne' hj] at hs
  rw [lowMajorant, zpow_neg, zpow_natCast]
  exact hs.trans_eq (by ring)

/-- At full removal from a zero trace the majorised inequality is exact. -/
theorem low_depletion_zero (b : ℕ) {C : ℝ} (hC : 0 < C) :
    Real.exp ((b : ℝ) / 2) * C ^ (-(b : ℤ)) * lowMajorant 0 C b =
      (0 : ℝ) ^ (b - b) := by
  have hq : (b : ℝ) * ((0 : ℝ) ^ 2 - C ^ 2) / (2 * C ^ 2) = -((b : ℝ) / 2) := by
    field_simp
    ring
  rw [lowMajorant, hq, zpow_neg, zpow_natCast, Nat.sub_self, pow_zero]
  rw [← mul_assoc, mul_assoc (Real.exp _), inv_mul_cancel₀ (pow_ne_zero b hC.ne'),
      mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

variable {ι : Type*}

/-- The multiplier outside the finite product in the depletion bound. -/
noncomputable def depletionMultiplier (s : Finset ι) (C : ι → ℝ) (j : ι → ℕ) : ℝ :=
  Real.exp ((∑ k ∈ s, (j k : ℝ)) / 2) * ∏ k ∈ s, C k ^ (-(j k : ℤ))

theorem depletionMultiplier_eq_prod (s : Finset ι) (C : ι → ℝ) (j : ι → ℕ) :
    depletionMultiplier s C j =
      ∏ k ∈ s, (Real.exp ((j k : ℝ) / 2) * C k ^ (-(j k : ℤ))) := by
  simp only [depletionMultiplier, Finset.prod_mul_distrib, div_eq_mul_inv,
    Finset.sum_mul, Real.exp_sum]

/-- Finite-product form of the low-frequency depletion inequality. -/
theorem low_depletion_prod (s : Finset ι) {x C : ι → ℝ} {b j : ι → ℕ}
    (hx : ∀ k ∈ s, 0 ≤ x k) (hC : ∀ k ∈ s, 0 < C k)
    (hj : ∀ k ∈ s, j k ≤ b k) :
    (∏ k ∈ s, x k ^ (b k - j k)) ≤
      depletionMultiplier s C j * ∏ k ∈ s, lowMajorant (x k) (C k) (b k) := by
  rw [depletionMultiplier_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun k hk => pow_nonneg (hx k hk) _)
    (fun k hk => low_depletion (hx k hk) (hC k hk) (hj k hk))

/-- The paper's depletion estimate with A the nonnegative product of all
other absolute factors. There is no lower bound on the actual traces. -/
theorem depleted_exterior (s : Finset ι) {x C : ι → ℝ} {b j : ι → ℕ}
    (hx : ∀ k ∈ s, 0 ≤ x k) (hC : ∀ k ∈ s, 0 < C k)
    (hj : ∀ k ∈ s, j k ≤ b k) {A : ℝ} (hA : 0 ≤ A) :
    A * (∏ k ∈ s, x k ^ (b k - j k)) ≤
      depletionMultiplier s C j * (A * ∏ k ∈ s, lowMajorant (x k) (C k) (b k)) := by
  rw [mul_left_comm (depletionMultiplier s C j)]
  exact mul_le_mul_of_nonneg_left (low_depletion_prod s hx hC hj) hA

theorem depletionMultiplier_le_one (s : Finset ι) {C : ι → ℝ} (j : ι → ℕ)
    (hC : ∀ k ∈ s, Real.exp (1 / 2) ≤ C k) :
    depletionMultiplier s C j ≤ 1 := by
  rw [depletionMultiplier_eq_prod]
  apply Finset.prod_le_one
  · intro k hk
    have hc : 0 < C k := lt_of_lt_of_le (Real.exp_pos _) (hC k hk)
    rw [zpow_neg, zpow_natCast]
    exact mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr (pow_nonneg hc.le _))
  · intro k hk
    have hc : 0 < C k := lt_of_lt_of_le (Real.exp_pos _) (hC k hk)
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hc _), one_mul,
      show (j k : ℝ) / 2 = (j k : ℝ) * (1 / 2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (hC k hk) _

/-- All factors unchanged by the removals are collected in A. For large
enough reference traces the original exterior majorant works unchanged. -/
theorem depleted_exterior_le_majorant (s : Finset ι) {x C : ι → ℝ} {b j : ι → ℕ}
    (hx : ∀ k ∈ s, 0 ≤ x k) (hC : ∀ k ∈ s, Real.exp (1 / 2) ≤ C k)
    (hj : ∀ k ∈ s, j k ≤ b k) {A : ℝ} (hA : 0 ≤ A) :
    A * (∏ k ∈ s, x k ^ (b k - j k)) ≤
      A * ∏ k ∈ s, lowMajorant (x k) (C k) (b k) := by
  have hc : ∀ k ∈ s, 0 < C k := fun k hk => lt_of_lt_of_le (Real.exp_pos _) (hC k hk)
  apply mul_le_mul_of_nonneg_left _ hA
  refine (low_depletion_prod s hx hc hj).trans ?_
  apply mul_le_of_le_one_left _ (depletionMultiplier_le_one s j hC)
  exact Finset.prod_nonneg fun k hk =>
    mul_nonneg (pow_nonneg (hc k hk).le _) (Real.exp_nonneg _)

end Hopkins
