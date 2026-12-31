import Hopkins.EightFactors

/-!
# Centered traces and their reciprocal powers

At a core normalized to arithmetic mean one, the linear term drops
out of each power sum. For the inverse power the same cancellation
uses the exact identity y⁻¹ - 1 = -(y-1) + y⁻¹ (y-1)².
-/
namespace Hopkins
open Finset

theorem tc_power_remainder {b : ℝ} (hb : 1 ≤ b) {x : ℂ} (hx : ‖x‖ ≤ b) (k : ℕ) :
    ‖x^k - 1 - (k:ℂ)*(x-1)‖ ≤ (k:ℝ)^2 * b^k * ‖x-1‖^2 := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  induction k with
  | zero => simp
  | succ k ih =>
    have he : x^(k+1) - 1 - ((k+1:ℕ):ℂ)*(x-1) =
        x*(x^k - 1 - (k:ℂ)*(x-1)) + (k:ℂ)*(x-1)^2 := by
      push_cast
      ring
    rw [he,Nat.cast_succ]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
    apply (add_le_add (mul_le_mul hx ih (norm_nonneg _) hbp.le) le_rfl).trans
    have hk : (k:ℝ) ≤ (2*(k:ℝ)+1)*b^(k+1) :=
      (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (k:ℝ) ≤ 2*(k:ℝ)+1).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (sq_nonneg ‖x-1‖))).trans
    exact le_of_eq (by ring)

theorem tc_inv_power_remainder {b : ℝ} (hb : 1 ≤ b) {x : ℂ} (hn : x ≠ 0)
    (hx : ‖x⁻¹‖ ≤ b) (k : ℕ) :
    ‖(x⁻¹)^k - 1 + (k:ℂ)*(x-1)‖ ≤ ((k:ℝ)+1)^2 * b^(k+2) * ‖x-1‖^2 := by
  have hbp : 0 < b := zero_lt_one.trans_le hb
  have he : (x⁻¹)^k - 1 + (k:ℂ)*(x-1) =
      ((x⁻¹)^k - 1 - (k:ℂ)*(x⁻¹-1)) + (k:ℂ)*x⁻¹*(x-1)^2 := by
    field_simp
    ring
  have hi : ‖x⁻¹-1‖ ≤ b * ‖x-1‖ := by
    have hi' : x⁻¹-1 = -(x⁻¹*(x-1)) := by rw [mul_sub,inv_mul_cancel₀ hn,mul_one]; ring
    rw [hi',norm_neg,norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
  have h₁ := (tc_power_remainder hb hx k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) (by positivity))
  have h₂ : (k:ℝ)*‖x⁻¹‖ ≤ (2*(k:ℝ)+1)*b^(k+2) := by
    have hbb : b ≤ b^(k+2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hb (by omega : 1 ≤ k+2)
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) k])
      (hx.trans hbb) (norm_nonneg _) (by positivity)
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖x-1‖))).trans_eq (by ring)

variable {d : ℕ} {y : Fin d → ℂˣ} {b : ℝ}

theorem tc_trace_linear_cancel (hm : tracePower y 1 = (d:ℂ)) (k : ℕ) :
    ∑ i, (k:ℂ)*((y i:ℂ)-1) = 0 := by
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [tracePower,pow_one] at hm
  simp [hm]

theorem tc_trace_bound (hb : 1 ≤ b) (hy : ∀ i, ‖(y i : ℂ)‖ ≤ b)
    (hm : tracePower y 1 = (d:ℂ)) (k : ℕ) :
    ‖tracePower y k - (d:ℂ)‖ ≤ (k:ℝ)^2 * b^k * ∑ i, ‖(y i:ℂ)-1‖^2 := by
  have he : tracePower y k - (d:ℂ) = ∑ i, ((y i:ℂ)^k - 1 - (k:ℂ)*((y i:ℂ)-1)) := by
    rw [sum_sub_distrib,tc_trace_linear_cancel hm,sum_sub_distrib]
    simp [tracePower]
  rw [he,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => tc_power_remainder hb (hy i) k)

theorem tc_trace_inv_bound (hb : 1 ≤ b) (hy : ∀ i, ‖(y i : ℂ)⁻¹‖ ≤ b)
    (hm : tracePower y 1 = (d:ℂ)) (k : ℕ) :
    ‖tracePower (fun i => (y i)⁻¹) k - (d:ℂ)‖ ≤
      ((k:ℝ)+1)^2 * b^(k+2) * ∑ i, ‖(y i:ℂ)-1‖^2 := by
  have he : tracePower (fun i => (y i)⁻¹) k - (d:ℂ) =
      ∑ i, (((y i:ℂ)⁻¹)^k - 1 + (k:ℂ)*((y i:ℂ)-1)) := by
    rw [sum_add_distrib,tc_trace_linear_cancel hm,sum_sub_distrib]
    simp [tracePower,Units.val_inv_eq_inv_val]
  rw [he,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    tc_inv_power_remainder hb (Units.ne_zero (y i)) (hy i) k)

end Hopkins
