import Hopkins.TCFlexible
import Hopkins.TCReady

/-!
# Quantitative removal of the core from the saddle calculation

The outer coordinates influence the eight-variable integral through a
single exponential error. The reference integral below is independent
of the outer coordinates and retains all mixed terms of the coupling.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Filter

def tcIdeal (A : Layout) (L : ℕ) (f : ℕ → ℕ) (w : Fin 8 → ℂˣ) :=
  (A.H.length:ℂ)^tailDegree A.first A.second L *
    (tailAverage A.first A.second L w * tcMain f A.H.length w)

/-- A fixed-dimensional signed estimate and absolute norm bound. -/
structure TailTest (A : Layout) (L : ℕ) (f : ℕ → ℕ) (a C e P : ℝ)
    (W : (Fin 8 → ℝ) → Fin 8 → ℂˣ) (K : (Fin 8 → ℝ) → ℂ) : Prop where
  moments : MonomialMoments (cubeMeasure 7) W K
  disk : ∀ᵐ t ∂cubeMeasure 7, ∀ i, ‖(W t i : ℂ)‖ ≤ a
  integrable : Integrable (fun t => K t * tcIdeal A L f (W t)) (cubeMeasure 7)
  absolute : (∫ t, ‖K t * tcIdeal A L f (W t)‖ ∂cubeMeasure 7) ≤ C*P
  signed : ‖(∫ t, K t * tcIdeal A L f (W t) ∂cubeMeasure 7) - ((e*P:ℝ):ℂ)‖ ≤ P/8

/-- This is a geometric condition on unscaled nodes, including the
exception count, without any estimate on an integral. -/
def NearCore {d : ℕ} (n : ℕ) (f : ℕ → ℕ) (ε H : ℝ) (z : Fin d → ℂˣ) : Prop :=
  ∃ u : ℂ, ∃ δ : ℝ, ∃ E : Finset (Fin d), ‖u‖ = 1 ∧ 0 ≤ δ ∧
    (∀ i, i ∉ E → ‖(z i:ℂ)-u‖ ≤ δ) ∧
    (∀ i, |‖(z i:ℂ)‖-1| ≤ ε) ∧ δ ≤ ε ∧ (E.card:ℝ) ≤ ε*d ∧
    4*((d:ℝ)*δ^2+9*E.card) ≤ H ∧
    ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → 4*((d:ℝ)*δ^2+9*E.card) ≤ ε*‖tracePower z k‖

def TraceReady {d : ℕ} (n : ℕ) (f : ℕ → ℕ) (b H : ℝ) (z : Fin d → ℂˣ) : Prop :=
  ∃ c : ℂˣ, tracePower z 1 = (d:ℂ)*(c:ℂ) ∧
    (∀ i, ‖(scaled c⁻¹ z i:ℂ)‖ ≤ b) ∧
    (∀ i, ‖(scaled c⁻¹ z i:ℂ)⁻¹‖ ≤ b) ∧
    tcVariance (scaled c⁻¹ z) ≤ H ∧
    (∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → (d:ℝ) ≤ 2*b^k * ‖tracePower (scaled c⁻¹ z) k‖) ∧
    (∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0)

theorem tc_near_core {b : ℝ} (hb : 1 < b) :
    ∃ ε > 0, ∀ {d n : ℕ} {f : ℕ → ℕ} {H : ℝ} {z : Fin d → ℂˣ},
      0 < d → NearCore n f ε H z → TraceReady n f b H z := by
  obtain ⟨ε,hε,h⟩ := tc_ready hb
  refine ⟨ε,hε,?_⟩
  rintro d n f H z hd ⟨u,δ,E,hu,hδ,hw,hz,hδ',he,hH,htr⟩
  obtain ⟨c,hm,hb₁,hb₂,hV,hr,hn⟩ := h hd hu hδ hw hz hδ' he htr
  exact ⟨c,hm,hb₁,hb₂,hV.trans hH,hr,hn⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {I T : Ω → ℂ} {e P C H : ℝ}

theorem tc_integral_error (hi : Integrable I μ) (ht : Integrable T μ)
    (ha : (∫ t, ‖I t‖ ∂μ) ≤ C*P) (hs : ‖(∫ t, I t ∂μ) - ((e*P:ℝ):ℂ)‖ ≤ P/8)
    (hp : 0 < P) (hH : 0 ≤ H) (he : ∀ᵐ t ∂μ, ∃ E : ℂ, T t = I t * Complex.exp E ∧ ‖E‖ ≤ H) :
    ‖∫ t, T t ∂μ‖ ≤ (C*Real.exp H)*P ∧
    (H ≤ 1 → 16*H*C ≤ 1 → ‖(∫ t, T t ∂μ) - ((e*P:ℝ):ℂ)‖ ≤ P/4) := by
  constructor
  · have hb : ∀ᵐ t ∂μ, ‖T t‖ ≤ Real.exp H * ‖I t‖ := by
      filter_upwards [he] with t h
      obtain ⟨E,heq,hE⟩ := h
      rw [heq,norm_mul,Complex.norm_exp,mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((Complex.re_le_norm E).trans hE)) (norm_nonneg _)
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae ht.norm (hi.norm.const_mul _) hb).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans_eq (by ring)
  · intro hh hc
    have hb : ∀ᵐ t ∂μ, ‖T t - I t‖ ≤ (2*H)*‖I t‖ := by
      filter_upwards [he] with t h
      obtain ⟨E,heq,hE⟩ := h
      rw [heq,show I t * Complex.exp E - I t = (Complex.exp E-1)*I t by ring,norm_mul]
      exact mul_le_mul_of_nonneg_right ((Complex.norm_exp_sub_one_le (hE.trans hh)).trans
        (mul_le_mul_of_nonneg_left hE (by norm_num))) (norm_nonneg _)
    have hl := integral_mono_ae (ht.sub hi).norm (hi.norm.const_mul _) hb
    rw [integral_const_mul] at hl
    have hn : 0 ≤ 2*H := by positivity
    have hx := hl.trans (mul_le_mul_of_nonneg_left ha hn)
    have hdiff : ‖(∫ t, T t ∂μ) - (∫ t, I t ∂μ)‖ ≤ P/8 := by
      rw [← integral_sub ht hi]
      exact (norm_integral_le_integral_norm _).trans (hx.trans (by
        linarith only [mul_le_mul_of_nonneg_right hc hp.le]))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ t, I t ∂μ) _).trans
      ((add_le_add hdiff hs).trans_eq (by ring))

end Hopkins
