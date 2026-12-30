import Hopkins.TCPower
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The full cross interaction of the centred core and the eight tail nodes

On a fixed compact disk the logarithm is expanded separately at every
factor. After subtracting the phase contribution, the centred inverse
traces give an absolute error proportional to the unnormalised variance.
This is an exact identity with an explicit bound independent of the rank.
-/
noncomputable section
namespace Hopkins
open Finset

variable {d : ℕ} {y : Fin d → ℂˣ} {w : Fin 8 → ℂˣ} {a b : ℝ}

private def crossMajor (a b : ℝ) (k : ℕ) := ((k:ℝ)+1)^2 * (a*b)^k * b^2

def tcCrossConst (a b : ℝ) := 8 * ∑' k, crossMajor a b k

theorem tcCrossConst_nonneg (ha : 0 ≤ a) (hb : 1 ≤ b) : 0 ≤ tcCrossConst a b := by
  have h : 0 ≤ b := zero_le_one.trans hb
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun k => by unfold crossMajor; positivity))

private theorem crossMajor_summable (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b < 1) :
    Summable (crossMajor a b) := by
  have h : 0 ≤ a*b := mul_nonneg ha (zero_le_one.trans hb)
  have h' : ‖a*b‖ < 1 := (Real.norm_of_nonneg h).trans_lt hab
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 h'
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 h').mul_left 2
  have h₀ := summable_geometric_of_lt_one h hab
  refine (((h₂.add h₁).add h₀).mul_right (b^2)).congr ?_
  intro k
  unfold crossMajor
  ring

private def crossLogError (y : Fin d → ℂˣ) (z : ℂ) :=
  (∑ i, Complex.log (1-z/(y i:ℂ))) - (d:ℂ) * Complex.log (1-z)

private theorem crossLog_sum {z : ℂ}
    (hz : ‖z‖ < 1) (hy : ∀ i, ‖z/(y i:ℂ)‖ < 1) :
    HasSum (fun k : ℕ => (z^k / k) * ((d:ℂ) - tracePower (fun i => (y i)⁻¹) k))
      (crossLogError y z) := by
  have h₁ := (Complex.hasSum_taylorSeries_neg_log hz).mul_left (d:ℂ)
  have h₂ : HasSum (fun k : ℕ => ∑ i, (z/(y i:ℂ))^k / k)
      (∑ i, -Complex.log (1-z/(y i:ℂ))) :=
    hasSum_sum fun i _ => Complex.hasSum_taylorSeries_neg_log (hy i)
  have h := h₁.sub h₂
  rw [Finset.sum_neg_distrib,mul_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg] at h
  apply h.congr_fun
  intro k
  rw [mul_sub,tracePower,Finset.mul_sum,mul_comm _ (d:ℂ)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Units.val_inv_eq_inv_val,inv_pow,div_pow]
  ring

private theorem crossLog_bound (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b < 1)
    (hy : ∀ i, ‖(y i : ℂ)⁻¹‖ ≤ b) (hm : tracePower y 1 = (d:ℂ))
    {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖crossLogError y z‖ ≤ (∑' k, crossMajor a b k) * ∑ i, ‖(y i:ℂ)-1‖^2 := by
  have hz' := hz.trans_lt ((le_mul_of_one_le_right ha hb).trans_lt hab)
  have hh (i : Fin d) : ‖z/(y i:ℂ)‖ < 1 := by
    rw [div_eq_mul_inv,norm_mul]
    exact (mul_le_mul hz (hy i) (norm_nonneg _) ha).trans_lt hab
  apply (crossLog_sum hz' hh).norm_le_of_bounded
    ((crossMajor_summable ha hb hab).hasSum.mul_right _)
  intro k
  have h₁ : ‖z^k / (k:ℂ)‖ ≤ a^k := by
    rw [norm_div,norm_pow,Complex.norm_natCast]
    rcases k.eq_zero_or_pos with rfl|hk
    · simp
    exact (div_le_self (by positivity) (Nat.one_le_cast.mpr hk)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz _)
  rw [norm_mul,norm_sub_rev]
  exact (mul_le_mul h₁ (tc_trace_inv_bound hb hy hm k) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [crossMajor,mul_pow,pow_add]; ring)

theorem tc_cross_bound (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b < 1)
    (hy : ∀ i, ‖(y i : ℂ)⁻¹‖ ≤ b) (hm : tracePower y 1 = (d:ℂ))
    (hw : ∀ v, ‖(w v : ℂ)‖ ≤ a) :
    ∃ E : ℂ, crossProduct y w = Complex.exp ((d:ℂ) * (∑ v, Complex.log (1-(w v : ℂ))) + E) ∧
      ‖E‖ ≤ tcCrossConst a b * ∑ i, ‖(y i:ℂ)-1‖^2 := by
  refine ⟨∑ v, crossLogError y (w v),?_,?_⟩
  · rw [crossProduct,Finset.mul_sum,← Finset.sum_add_distrib,Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [crossLogError,add_sub_cancel,Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hn : ‖(w v:ℂ)/(y i:ℂ)‖ < 1 := by
      rw [div_eq_mul_inv,norm_mul]
      exact (mul_le_mul (hw v) (hy i) (norm_nonneg _) ha).trans_lt hab
    have hne : 1 - (w v : ℂ) / (y i : ℂ) ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he,norm_one] at hn
      exact lt_irrefl _ hn
    exact (Complex.exp_log hne).symm
  · apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (s := Finset.univ) (fun v _ => crossLog_bound ha hb hab hy hm (hw v))).trans_eq
    simp [tcCrossConst,mul_assoc]

end Hopkins
