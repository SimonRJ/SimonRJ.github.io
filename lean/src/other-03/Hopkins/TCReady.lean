import Hopkins.TCMean
import Hopkins.TCSeries

/-!
# Trace expansion conditions from a geometric estimate on the unscaled core

The denominator test is imposed directly on the original power sums.
It controls every active frequency, with no logarithmic cutoff. We use
a slightly smaller base twice, once to estimate each centered power
and once to pay for the change of scale by the arithmetic mean.
-/
namespace Hopkins
open Finset

private theorem tc_base_between {B : ℝ} (hB : 1 < B) :
    ∃ b : ℝ, 1 < b ∧ b^2 < B := by
  have hb : 1 < Real.sqrt B := by
    rw [Real.lt_sqrt (by norm_num)]
    simpa only [one_pow] using hB
  obtain ⟨b,hb₁,hb₂⟩ := exists_between hb
  exact ⟨b,hb₁,(Real.lt_sqrt (zero_le_one.trans hb₁.le)).mp hb₂⟩

variable {d : ℕ} {z : Fin d → ℂˣ} {c : ℂˣ} {b B C : ℝ}

private theorem tc_mean_upper (hd : 0 < d) (hm : tracePower z 1 = (d:ℂ)*(c:ℂ))
    (hy : ∀ i, ‖(z i:ℂ)‖ ≤ b) : ‖(c:ℂ)‖ ≤ b := by
  have h : ‖∑ i, (z i:ℂ)‖ ≤ d*b :=
    (norm_sum_le _ _).trans (by
      simpa only [card_fin,nsmul_eq_mul] using
        sum_le_card_nsmul univ (fun i => ‖(z i:ℂ)‖) b (fun i _ => hy i))
  simp only [tracePower,pow_one] at hm
  rw [hm,norm_mul,Complex.norm_natCast] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr hd)

private theorem tc_change_scale (z : Fin d → ℂˣ) (c : ℂˣ) (k : ℕ) :
    tracePower z k = (c:ℂ)^k * tracePower (scaled c⁻¹ z) k := by
  rw [tracePower_scaled,Units.val_inv_eq_inv_val,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ (Units.ne_zero c),one_pow,one_mul]

private theorem tc_scaled_ratio (hb : 1 < b) (hB : b^2 < B) (hC : 0 < C)
    (hpow : ∀ k : ℕ, (k:ℝ)^2 * (b^2)^k ≤ C * B^k)
    (hm : tracePower z 1 = (d:ℂ)*(c:ℂ)) (hc : ‖(c:ℂ)‖ ≤ b)
    (hy : ∀ i, ‖(scaled c⁻¹ z i:ℂ)‖ ≤ b)
    {k : ℕ} (hsmall : tcVariance (scaled c⁻¹ z) ≤ C⁻¹ * ‖tracePower z k‖) :
    (d:ℝ) ≤ 2*B^k * ‖tracePower (scaled c⁻¹ z) k‖ := by
  let y := scaled c⁻¹ z
  let R := tracePower y k
  have hp := zero_lt_one.trans hb
  have hB' : 1 ≤ B := (one_le_pow₀ hb.le (n:=2)).trans hB.le
  have hbp : 0 < B := zero_lt_one.trans_le hB'
  have hsc : ‖tracePower z k‖ ≤ b^k * ‖R‖ := by
    rw [tc_change_scale z c k,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc k) (norm_nonneg _)
  have hvar := hsmall.trans (mul_le_mul_of_nonneg_left hsc (inv_nonneg.mpr hC.le))
  have hr : ‖R - (d:ℂ)‖ ≤ B^k * ‖R‖ := by
    calc
      _ ≤ (k:ℝ)^2 * b^k * tcVariance y := tc_trace_bound hb.le hy (tc_scaled_center hm) k
      _ ≤ (k:ℝ)^2 * b^k * (C⁻¹ * (b^k * ‖R‖)) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = ((k:ℝ)^2 * (b^2)^k) * (C⁻¹ * ‖R‖) := by ring
      _ ≤ (C * B^k) * (C⁻¹ * ‖R‖) := mul_le_mul_of_nonneg_right (hpow k) (by positivity)
      _ = _ := by field_simp; ring
  have htr : (d:ℝ) ≤ ‖R‖ + ‖R - (d:ℂ)‖ := by
    simpa only [Complex.norm_natCast] using norm_le_norm_add_norm_sub R (d:ℂ)
  have hl := le_mul_of_one_le_left (norm_nonneg R) (one_le_pow₀ hB' (n:=k))
  exact (htr.trans (add_le_add hl hr)).trans_eq (by change _ = 2*B^k * ‖R‖; ring)

theorem tc_ready {B : ℝ} (hB : 1 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d n : ℕ} {f : ℕ → ℕ} {z : Fin d → ℂˣ} {u : ℂ}
      {E : Finset (Fin d)} {δ : ℝ},
      0 < d → ‖u‖ = 1 → 0 ≤ δ → (∀ i, i ∉ E → ‖(z i:ℂ)-u‖ ≤ δ) →
      (∀ i, |‖(z i:ℂ)‖-1| ≤ ε) → δ ≤ ε → (E.card:ℝ) ≤ ε*d →
      (∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → 4*((d:ℝ)*δ^2+9*E.card) ≤ ε*‖tracePower z k‖) →
      ∃ c : ℂˣ, tracePower z 1 = (d:ℂ)*(c:ℂ) ∧
        (∀ i, ‖(scaled c⁻¹ z i:ℂ)‖ ≤ B) ∧
        (∀ i, ‖(scaled c⁻¹ z i:ℂ)⁻¹‖ ≤ B) ∧
        tcVariance (scaled c⁻¹ z) ≤ 4*((d:ℝ)*δ^2+9*E.card) ∧
        (∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 →
          (d:ℝ) ≤ 2*B^k * ‖tracePower (scaled c⁻¹ z) k‖) ∧
        (∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0) := by
  obtain ⟨b,hb,hb'⟩ := tc_base_between hB
  obtain ⟨C,hC,hpow⟩ := tc_power_envelope (one_le_pow₀ hb.le) hb' 2
  obtain ⟨η,hη,hcontrol⟩ := tc_mean_control hb
  let ε := min η (min (b-1) C⁻¹)
  have he₁ : ε ≤ η := min_le_left _ _
  have he₂ : ε ≤ b-1 := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : ε ≤ C⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,lt_min hη (lt_min (sub_pos.mpr hb) (inv_pos.mpr hC)),?_⟩
  intro d n f z u E δ hd hu hδ hg hr hδ' hf hraw
  obtain ⟨c,hm,_,hy,hy',hv⟩ := hcontrol hd hu hδ hg
    (fun i => (hr i).trans he₁) (hδ'.trans he₁)
    (hf.trans (mul_le_mul_of_nonneg_right he₁ (Nat.cast_nonneg _)))
  have hc : ‖(c:ℂ)‖ ≤ b := tc_mean_upper hd hm (fun i => by
    linarith only [(abs_le.mp (hr i)).2,he₂])
  have hbB : b ≤ B := by nlinarith only [hb,hb']
  have hrat (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n) (hfk : f k ≠ 0) :
      (d:ℝ) ≤ 2*B^k * ‖tracePower (scaled c⁻¹ z) k‖ :=
    tc_scaled_ratio hb hb' hC hpow hm hc hy
      ((hv.trans (hraw _ hk hk' hfk)).trans
        (mul_le_mul_of_nonneg_right he₃ (norm_nonneg _)))
  refine ⟨c,hm,fun i => (hy i).trans hbB,fun i => (hy' i).trans hbB,hv,hrat,?_⟩
  intro k hk hk' hfk hz
  have he := hrat _ hk hk' hfk
  rw [tracePower_scaled,hz,mul_zero,norm_zero,mul_zero] at he
  exact not_le.mpr (Nat.cast_pos.mpr hd : (0:ℝ) < d) he

end Hopkins
