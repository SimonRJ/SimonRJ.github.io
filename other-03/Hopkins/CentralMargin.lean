import Hopkins.CoreError

/-! A central contribution with a strict quantitative margin absorbs
an exterior term controlled only in absolute value. -/
noncomputable section
namespace Hopkins
open MeasureTheory

def Margin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U V : Ω → ℂ)
    (S : Set Ω) (P : ℝ) : Prop :=
  let M := ∫ x in S, ‖U x‖ ∂μ
  MeasurableSet S ∧ 0 < M ∧ M/2 ≤ (∫ x in S, (U x).re ∂μ) ∧
    (∫ x in S, ‖V x - ((-P:ℝ):ℂ) * U x‖ ∂μ) ≤ P*M/4 ∧
    (∫ x in Sᶜ, ‖V x‖ ∂μ) ≤ P*M/8

theorem margin_negative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → ℂ} {S : Set Ω} {P : ℝ} (hu : Integrable U μ) (hv : Integrable V μ)
    (hp : 0 < P) (h : Margin μ U V S P) : (∫ x, (V x).re ∂μ) < 0 := by
  obtain ⟨hs,hm,hmain,herr,hout⟩ := h
  have hcore := (signed_integral_le (μ := μ.restrict S) hu.integrableOn
    hv.integrableOn (-P)).trans herr
  have hv' : Integrable (fun x => (V x).re) μ := hv.re
  have htail : (∫ x in Sᶜ, (V x).re ∂μ) ≤ ∫ x in Sᶜ, ‖V x‖ ∂μ :=
    integral_mono hv'.integrableOn hv.norm.integrableOn (fun x => Complex.re_le_norm (V x))
  rw [← integral_add_compl hs hv']
  linarith only [hcore,htail.trans hout,mul_le_mul_of_nonneg_left hmain hp.le,mul_pos hp hm]

end Hopkins
