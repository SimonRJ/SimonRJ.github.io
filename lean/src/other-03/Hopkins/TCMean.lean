import Hopkins.RescaledTail
import Hopkins.TCRatio

/-!
# Variance of the normalized core

A small exceptional set is charged only for its individual labels.
The mean need not be a unit complex number. Centering before division
makes the first-order term of each trace vanish exactly.
-/
namespace Hopkins
open Finset
open scoped ComplexConjugate

variable {d : ℕ} {z : Fin d → ℂˣ} {c : ℂˣ} {u : ℂ} {δ : ℝ} {E : Finset (Fin d)}

theorem tc_variance_identity (hm : tracePower z 1 = (d:ℂ) * (c:ℂ)) (u : ℂ) :
    ∑ i, ‖(z i:ℂ)-u‖^2 = (∑ i, ‖(z i:ℂ)-(c:ℂ)‖^2) + d * ‖(c:ℂ)-u‖^2 := by
  have hz : ∑ i, ((z i:ℂ)-(c:ℂ)) = 0 := by
    simp only [tracePower,pow_one] at hm
    simp [sum_sub_distrib,hm]
  have he (i : Fin d) : ‖(z i:ℂ)-u‖^2 =
      ‖(z i:ℂ)-(c:ℂ)‖^2 + ‖(c:ℂ)-u‖^2 +
        2 * (((z i:ℂ)-(c:ℂ))*conj ((c:ℂ)-u)).re := by
    simpa only [Complex.sq_norm,sub_add_sub_cancel] using
      Complex.normSq_add ((z i:ℂ)-(c:ℂ)) ((c:ℂ)-u)
  simp only [he,sum_add_distrib,sum_const,card_fin,nsmul_eq_mul,← mul_sum,← Complex.re_sum,
    ← sum_mul,hz,zero_mul,Complex.zero_re,mul_zero,add_zero]

theorem tc_variance (hm : tracePower z 1 = (d:ℂ) * (c:ℂ)) (hc : 1/2 ≤ ‖(c:ℂ)‖) (u : ℂ) :
    ∑ i, ‖(scaled c⁻¹ z i:ℂ)-1‖^2 ≤ 4 * ∑ i, ‖(z i:ℂ)-u‖^2 := by
  rw [tc_variance_identity hm u]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by positivity : 0 ≤ (d:ℝ) * ‖(c:ℂ)-u‖^2)) (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  have he : (scaled c⁻¹ z i:ℂ)-1 = (c:ℂ)⁻¹*((z i:ℂ)-(c:ℂ)) := by
    rw [scaled,Units.val_mul,Units.val_inv_eq_inv_val,mul_sub,inv_mul_cancel₀ (Units.ne_zero c)]
  have hc' : ‖(c:ℂ)‖⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ (by linarith only [hc])]
    linarith only [hc]
  rw [he,norm_mul,norm_inv,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) hc' 2).trans (by norm_num)

private theorem tc_exception_sum {f : Fin d → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (h : ∀ i, i ∉ E → f i ≤ A) (h' : ∀ i, f i ≤ B) :
    ∑ i, f i ≤ d * A + B * E.card := by
  calc
    _ ≤ ∑ i : Fin d, (A + if i ∈ E then B else 0) := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ E
      · rw [if_pos hi]
        exact (h' i).trans (le_add_of_nonneg_left hA)
      · rw [if_neg hi,add_zero]
        exact h i hi
    _ = _ := by
      rw [sum_add_distrib,sum_ite_mem]
      simp [mul_comm]

private theorem tc_deviation (hu : ‖u‖ = 1) (hb : ∀ i, ‖(z i:ℂ)‖ ≤ 2) (i : Fin d) :
    ‖(z i:ℂ)-u‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith only [hu,hb i])

theorem tc_variance_near (hm : tracePower z 1 = (d:ℂ) * (c:ℂ)) (hc : 1/2 ≤ ‖(c:ℂ)‖)
    (hu : ‖u‖ = 1) (hδ : 0 ≤ δ) (hg : ∀ i, i ∉ E → ‖(z i:ℂ)-u‖ ≤ δ)
    (hb : ∀ i, ‖(z i:ℂ)‖ ≤ 2) :
    ∑ i, ‖(scaled c⁻¹ z i:ℂ)-1‖^2 ≤ 4 * ((d:ℝ)*δ^2 + 9*E.card) := by
  refine (tc_variance hm hc u).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine tc_exception_sum (pow_nonneg hδ 2) (fun i hi => ?_) (fun i => ?_)
  · exact pow_le_pow_left₀ (norm_nonneg _) (hg i hi) 2
  · exact (pow_le_pow_left₀ (norm_nonneg _) (tc_deviation hu hb i) 2).trans (by norm_num)

theorem tc_mean_near {c₀ : ℂ} (hd : 0 < d) (hm : tracePower z 1 = (d:ℂ) * c₀)
    (hu : ‖u‖ = 1) (hδ : 0 ≤ δ) (hg : ∀ i, i ∉ E → ‖(z i:ℂ)-u‖ ≤ δ)
    (hb : ∀ i, ‖(z i:ℂ)‖ ≤ 2) {ε : ℝ} (hδ' : δ ≤ ε) (hf : (E.card:ℝ) ≤ ε*d) :
    ‖c₀-u‖ ≤ 4*ε := by
  have he : (d:ℂ)*(c₀-u) = ∑ i, ((z i:ℂ)-u) := by
    simp only [tracePower,pow_one] at hm
    simp [mul_sub,sum_sub_distrib,hm]
  have hs := (norm_sum_le _ _).trans (tc_exception_sum hδ hg (tc_deviation hu hb))
  rw [← he,norm_mul,Complex.norm_natCast] at hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  linarith only [hs,hf,mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

theorem tc_scaled_center (hm : tracePower z 1 = (d:ℂ) * (c:ℂ)) :
    tracePower (scaled c⁻¹ z) 1 = (d:ℂ) := by
  rw [tracePower_scaled,hm,pow_one,Units.val_inv_eq_inv_val,mul_left_comm,
    inv_mul_cancel₀ (Units.ne_zero c),mul_one]

theorem tc_mean_control {b : ℝ} (hb' : 1 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {d : ℕ} {z : Fin d → ℂˣ} {u : ℂ} {E : Finset (Fin d)} {δ : ℝ},
      0 < d → ‖u‖ = 1 → 0 ≤ δ → (∀ i, i ∉ E → ‖(z i:ℂ)-u‖ ≤ δ) →
      (∀ i, |‖(z i:ℂ)‖-1| ≤ ε) → δ ≤ ε → (E.card:ℝ) ≤ ε*d →
      ∃ c : ℂˣ, tracePower z 1 = (d:ℂ)*(c:ℂ) ∧ 1/2 ≤ ‖(c:ℂ)‖ ∧
        (∀ i, ‖(scaled c⁻¹ z i:ℂ)‖ ≤ b) ∧
        (∀ i, ‖(scaled c⁻¹ z i:ℂ)⁻¹‖ ≤ b) ∧
        (∑ i, ‖(scaled c⁻¹ z i:ℂ)-1‖^2) ≤ 4*((d:ℝ)*δ^2+9*E.card) := by
  have hb := zero_lt_one.trans hb'
  let ε := min (1/8:ℝ) ((b-1)/(4*b+4))
  have hε : 0 < ε := by unfold ε; have := sub_pos.mpr hb'; positivity
  have hε' : ε ≤ 1/8 := min_le_left _ _
  have hbound : ε*(4*b+4) ≤ b-1 := (le_div_iff₀ (by positivity : 0 < 4*b+4)).mp
    (min_le_right _ _)
  refine ⟨ε,hε,?_⟩
  intro d z u E δ hd hu hδ hg hr hδ' hf
  let c₀ := tracePower z 1 / (d:ℂ)
  have hm : tracePower z 1 = (d:ℂ)*c₀ :=
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')).symm
  have hb₂ (i : Fin d) : ‖(z i:ℂ)‖ ≤ 2 := by linarith only [(abs_le.mp (hr i)).2,hε']
  have hc₀ := (abs_norm_sub_norm_le c₀ u).trans (tc_mean_near hd hm hu hδ hg hb₂ hδ' hf)
  rw [hu,abs_le] at hc₀
  have hhalf : 1/2 ≤ ‖c₀‖ := by linarith only [hc₀.1,hε']
  have hpos : 0 < ‖c₀‖ := by linarith only [hhalf]
  let c := Units.mk0 c₀ (norm_pos_iff.mp hpos)
  refine ⟨c,hm,hhalf,?_,?_,tc_variance_near (c:=c) hm hhalf hu hδ hg hb₂⟩
  · intro i
    rw [scaled,Units.val_mul,Units.val_inv_eq_inv_val,norm_mul,norm_inv,inv_mul_eq_div]
    change ‖(z i:ℂ)‖ / ‖c₀‖ ≤ b
    rw [div_le_iff₀ hpos]
    linarith only [hbound,hε,(abs_le.mp (hr i)).2,mul_le_mul_of_nonneg_left hc₀.1 hb.le]
  · intro i
    rw [scaled,Units.val_mul,Units.val_inv_eq_inv_val,norm_inv,norm_mul,norm_inv,inv_mul_eq_div,
      inv_div]
    change ‖c₀‖ / ‖(z i:ℂ)‖ ≤ b
    rw [div_le_iff₀ (norm_pos_iff.mpr (Units.ne_zero (z i)))]
    linarith only [hbound,mul_pos hε hb,hc₀.2,mul_le_mul_of_nonneg_left (abs_le.mp (hr i)).1 hb.le]

end Hopkins
