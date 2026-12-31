import Hopkins.SymCore

/-!
# An L¹ error estimate sufficient for a negative character

The residual is defined pointwise from the two actual symmetrised
integrands. Its L¹ norm bounds the real signed integral, and the
extraction theorem identifies the latter with the exact integer.
-/
noncomputable section
namespace Hopkins
open MeasureTheory OPAC038

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a₁ a₂ : ℂ}

/-- Control the difference of the real integrals by the L¹ error of
the complex integrands. -/
theorem signed_integral_le {U V : Ω → ℂ} (hu : Integrable U μ) (hv : Integrable V μ)
    (p : ℝ) :
    (∫ s, (V s).re ∂μ) - p * (∫ s, (U s).re ∂μ) ≤
      ∫ s, ‖V s - (p:ℂ) * U s‖ ∂μ := by
  have h1 : Integrable (fun s => (V s).re) μ := hv.re
  have h2 : Integrable (fun s => (U s).re) μ := hu.re
  have h3 : Integrable (fun s => V s - (p:ℂ) * U s) μ := hv.sub (hu.const_mul _)
  rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul p)]
  apply integral_mono (h1.sub (h2.const_mul p)) h3.norm
  intro s
  simpa [Complex.mul_re] using Complex.re_le_norm (V s - (p:ℂ) * U s)

/-- The bound is one-sided, so there is no need to infer an actual leading
term from a sign. The factor 2 comes from the required signed core mass. -/
theorem signed_integral_negative {U V : Ω → ℂ} (hu : Integrable U μ) (hv : Integrable V μ)
    (b T ε : ℝ) (hT : 0 < T) (hM : 0 < ∫ s, ‖U s‖ ∂μ)
    (hmain : (∫ s, ‖U s‖ ∂μ) / 2 ≤ ∫ s, (U s).re ∂μ)
    (herror : (∫ s, ‖V s - ((T*b : ℝ) : ℂ) * U s‖ ∂μ) ≤ ε * (T * ∫ s, ‖U s‖ ∂μ))
    (hneg : b + 2*ε < 0) (heps : 0 ≤ ε) :
    (∫ s, (V s).re ∂μ) < 0 := by
  have herr := (signed_integral_le hu hv (T*b)).trans herror
  have hb : b < 0 := by linarith only [hneg,heps]
  have hcore := mul_le_mul_of_nonpos_left hmain (mul_neg_of_pos_of_neg hT hb).le
  have hgap := mul_neg_of_neg_of_pos hneg (mul_pos hT hM)
  linarith only [herr,hcore,hgap]

theorem core_error_sign (ha : PeakWitness g q₁ u a₁) (hb : PeakWitness g' q₂ v a₂)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin A.H.length → ℂˣ} {J : Ω → ℂ} (hz : CoreMoments μ Z J)
    (b T ε : ℝ) (hT : 0 < T)
    (hM : 0 < ∫ s, ‖J s * symCore A L n f (Z s)‖ ∂μ)
    (hmain : (∫ s, ‖J s * symCore A L n f (Z s)‖ ∂μ) / 2 ≤
      ∫ s, (J s * symCore A L n f (Z s)).re ∂μ)
    (herror : (∫ s, ‖J s * symPeak ha hb A L n f (Z s) -
      ((T*b : ℝ) : ℂ) * (J s * symCore A L n f (Z s))‖ ∂μ) ≤
        ε * (T * ∫ s, ‖J s * symCore A L n f (Z s)‖ ∂μ))
    (hneg : b + 2*ε < 0) (heps : 0 ≤ ε) :
    Character.value n (A.row L) f < 0 := by
  have hu := symCore_integrable A L n hn f hz
  have hv := (sym_extraction ha hb A L n hn f hz).1
  have h := signed_integral_negative hu hv b T ε hT hM hmain herror hneg heps
  rw [(sym_extraction_real ha hb A L n hn f hz).2] at h
  exact_mod_cast h

end Hopkins
