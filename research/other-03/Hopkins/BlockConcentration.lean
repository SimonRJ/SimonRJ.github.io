import Hopkins.RandomBlock
import Hopkins.ExponentialMGF

/-!
# Concentration reduction for boundary power-series blocks

The block begins at m⁴. At a point of the closed disk both real
projections have coefficients at most 1/m⁴ in modulus. Exponential
Markov at t = m³/64 gives decay in m² after a union bound over signs.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory Real

theorem measurable_randomBlock [Palette] (m : ℕ) (z : ℂ) :
    Measurable (fun ω => randomBlock ω m z) := by
  apply Finset.measurable_sum
  intro k _
  have hm : Measurable (fun ω => limitCoeff (exponentialX ω) 1 k) := by
    by_cases hk : k = 0
    · simp only [limitCoeff,if_pos hk]
      exact measurable_const
    · simp only [limitCoeff,if_neg hk,div_one]
      exact ((measurable_exponentialX k).sub_const _).div_const _
  exact (Complex.measurable_ofReal.comp hm).mul_const _

theorem measurableSet_randomBlock_bad [Palette] (m : ℕ) (z : ℂ) :
    MeasurableSet {ω | 1 / (m:ℝ) < ‖randomBlock ω m z‖} :=
  measurableSet_lt measurable_const (measurable_randomBlock m z).norm

private theorem exp_tail {S : (ℕ → ℝ) → ℝ} {x v t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun ω => exp (t * S ω)) model)
    (hb : (∫ ω, exp (t * S ω) ∂model) ≤ exp v) :
    model.real {ω | x < S ω} ≤ exp (v - t*x) := by
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => (exp_pos _).le)) hi (exp (t*x))
  have hsub : {ω | x < S ω} ⊆ {ω | exp (t*x) ≤ exp (t * S ω)} :=
    fun _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt h) ht.le)
  rw [exp_sub]
  apply (measureReal_mono hsub).trans
  apply (le_div_iff₀ (exp_pos _)).mpr
  rw [mul_comm]
  exact hm.trans hb

private theorem real_block_right [Palette] {m : ℕ} (hm : 0 < m)
    (a : ℕ → ℝ) (ha : ∀ k ∈ Finset.Ico (m^4) ((2*m)^4), |a k| ≤ 1 / (m : ℝ)^4) :
    model.real {ω | 1 / (2 * (m:ℝ)) <
      ∑ k ∈ Finset.Ico (m^4) ((2*m)^4), a k * (exponentialX ω k - 1)} ≤
      exp (-((m:ℝ)^2/256)) := by
  let s := Finset.Ico (m^4) ((2*m)^4)
  let t := (m : ℝ)^3 / 64
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have ht : 0 < t := by unfold t; positivity
  have hu (k : ℕ) (hk : k ∈ s) : |t * a k| ≤ 1 / (64 * (m:ℝ)) := by
    rw [abs_mul,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_left (ha k hk) ht.le).trans_eq
    unfold t
    field_simp
    ring
  have hmg := weighted_mgf s a t (fun k hk => (hu k hk).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [h1])))
  apply (exp_tail (S := fun ω => ∑ k ∈ s, a k * (exponentialX ω k - 1))
    (x := 1 / (2 * (m:ℝ))) ht hmg.1 hmg.2).trans
  apply exp_le_exp.mpr
  have hc : (s.card : ℝ) ≤ (2 * (m:ℝ))^4 := by
    have he : s.card ≤ (2*m)^4 := by unfold s;rw [Nat.card_Ico];exact Nat.sub_le _ _
    exact_mod_cast he
  have hs : (∑ k ∈ s, (t * a k)^2) ≤ (m:ℝ)^2 / 256 := by
    have hmax := Finset.sum_le_card_nsmul s (fun k => (t * a k)^2)
      ((1 / (64 * (m:ℝ)))^2) (fun k hk => by
        dsimp only
        rw [← sq_abs (t * a k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu k hk) 2)
    rw [nsmul_eq_mul] at hmax
    apply hmax.trans
    apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
    field_simp
    ring
  have hshift : t * (1 / (2 * (m:ℝ))) = (m : ℝ)^2 / 128 := by
    unfold t
    field_simp
    ring
  rw [hshift]
  linarith only [hs]

private theorem real_block_tail [Palette] {m : ℕ} (hm : 0 < m)
    (a : ℕ → ℝ) (ha : ∀ k ∈ Finset.Ico (m^4) ((2*m)^4), |a k| ≤ 1 / (m : ℝ)^4) :
    model.real {ω | 1 / (2 * (m:ℝ)) <
      |∑ k ∈ Finset.Ico (m^4) ((2*m)^4), a k * (exponentialX ω k - 1)|} ≤
      2 * exp (-((m:ℝ)^2/256)) := by
  let S (ω : ℕ → ℝ) := ∑ k ∈ Finset.Ico (m^4) ((2*m)^4), a k * (exponentialX ω k - 1)
  let x := 1 / (2 * (m:ℝ))
  have hplus := real_block_right hm a ha
  have hminus := real_block_right hm (fun k => -a k) (fun k hk => by
    rw [abs_neg];exact ha k hk)
  simp only [neg_mul,Finset.sum_neg_distrib] at hminus
  rw [two_mul (exp _)]
  apply le_trans _ (add_le_add hplus hminus)
  apply le_trans _ (measureReal_union_le _ _)
  exact measureReal_mono fun ω h => lt_abs.mp (show x < |S ω| from h)

theorem randomBlock_tail [Palette] {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    model.real {ω | 1 / (m:ℝ) < ‖randomBlock ω m z‖} ≤
      4 * exp (-((m:ℝ)^2/256)) := by
  let s := Finset.Ico (m^4) ((2*m)^4)
  have hw (k : ℕ) (hk : k ∈ s) {b : ℝ} (hb : |b| ≤ ‖z ^ k‖) :
      |b / k| ≤ 1 / (m : ℝ)^4 := by
    have he : (m:ℝ)^4 ≤ (k:ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have h1 : |b| ≤ 1 := hb.trans (by
      rw [norm_pow]
      simpa using pow_le_pow_left₀ (norm_nonneg z) hz k)
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans
      (one_div_le_one_div_of_le (by positivity) he)
  have hr := real_block_tail hm (fun k => (z ^ k).re / k)
    (fun k hk => hw k hk (Complex.abs_re_le_norm _))
  have hi := real_block_tail hm (fun k => (z ^ k).im / k)
    (fun k hk => hw k hk (Complex.abs_im_le_norm _))
  have hcoef (ω : ℕ → ℝ) (k : ℕ) (b : ℝ) :
      b / k * (exponentialX ω k - 1) = limitCoeff (exponentialX ω) 1 k * b := by
    by_cases hk : k = 0
    · simp [hk,limitCoeff]
    · rw [limitCoeff,if_neg hk,div_one]
      ring
  simp only [hcoef] at hr hi
  apply le_trans _ ((add_le_add hr hi).trans_eq (by ring))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro ω hω
  have hv := (show 1 / (m:ℝ) < ‖randomBlock ω m z‖ from hω).trans_le
    (Complex.norm_le_abs_re_add_abs_im _)
  simp only [randomBlock,Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at hv
  simp only [Set.mem_union,Set.mem_setOf_eq]
  have ht : 1 / (m:ℝ) = 2 * (1 / (2 * (m:ℝ))) := by ring
  by_contra! hn
  linarith only [hv,ht,hn.1,hn.2]

end Hopkins
