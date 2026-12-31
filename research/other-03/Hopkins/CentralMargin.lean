import Hopkins.CoreError

/-! A central contribution with a strict quantitative margin absorbs
an exterior term controlled only in absolute value. -/
noncomputable section
namespace Hopkins
open MeasureTheory

def Margin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U V : Ω → ℂ)
    (S : Set Ω) (e P : ℝ) : Prop :=
  let M := ∫ x in S, ‖U x‖ ∂μ
  MeasurableSet S ∧ 0 < M ∧ M/2 ≤ (∫ x in S, (U x).re ∂μ) ∧
    (∫ x in S, ‖V x - ((e*P:ℝ):ℂ) * U x‖ ∂μ) ≤ P*M/4 ∧
    (∫ x in Sᶜ, ‖V x‖ ∂μ) ≤ P*M/8

theorem margin_sign {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℂ} {S : Set Ω} {e P : ℝ} (he : e = 1 ∨ e = -1) (hu : Integrable U μ) (hv : Integrable V μ)
    (hp : 0 < P) (h : Margin μ U V S e P) : 0 < e * ∫ x, (V x).re ∂μ := by
  obtain ⟨hs,hm,hmain,herr,hout⟩ := h
  have hv' : Integrable (fun x => (V x).re) μ := hv.re
  have htail : |∫ x in Sᶜ, (V x).re ∂μ| ≤ ∫ x in Sᶜ, ‖V x‖ ∂μ :=
    (abs_integral_le_integral_abs).trans (integral_mono hv'.integrableOn.abs
      hv.norm.integrableOn (fun x => Complex.abs_re_le_norm (V x)))
  have ht := abs_le.mp (htail.trans hout)
  rw [← integral_add_compl hs hv']
  rcases he with rfl | rfl
  · have hcore := (signed_integral_le (μ := μ.restrict S) hu.integrableOn.neg
      hv.integrableOn.neg (1*P)).trans (le_trans (le_of_eq (integral_congr_ae
        (Filter.Eventually.of_forall fun x => by
          show ‖-V x - ((1*P:ℝ):ℂ) * -U x‖ = ‖V x - ((1*P:ℝ):ℂ) * U x‖
          rw [← norm_neg]; congr 1; ring))) herr)
    simp only [Pi.neg_apply,Complex.neg_re,integral_neg,one_mul] at hcore
    linarith only [hcore,ht.1,mul_le_mul_of_nonneg_left hmain hp.le,mul_pos hp hm]
  · have hcore := (signed_integral_le (μ := μ.restrict S) hu.integrableOn
      hv.integrableOn (-1*P)).trans herr
    linarith only [hcore,ht.2,mul_le_mul_of_nonneg_left hmain hp.le,mul_pos hp hm]

end Hopkins
