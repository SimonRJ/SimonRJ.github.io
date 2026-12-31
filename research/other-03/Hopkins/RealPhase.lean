import Hopkins.MoveDeriv
import Hopkins.PhaseLimit

/-! Conjugation of analytic phases and regularity of moved tangents. -/
namespace Hopkins
open Filter Topology Set
open scoped ComplexConjugate

theorem phaseSeries_conj (a : ℕ → ℝ) (z : ℂ) :
    phaseSeries a (conj z) = conj (phaseSeries a z) := by
  simp [phaseSeries,Complex.conj_tsum]

theorem deriv_conj {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hc : ∀ z ∈ Metric.ball (0:ℂ) 1, g (conj z) = conj (g z)) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv g (conj z) = conj (deriv g z) := by
  have hz' : z ∈ Metric.ball (0:ℂ) 1 := by rwa [Metric.mem_ball,dist_zero_right]
  have hz'' : Complex.conjCLE z ∈ Metric.ball (0:ℂ) 1 := by
    rwa [Metric.mem_ball,dist_zero_right,Complex.conjCLE_apply,Complex.norm_conj]
  have he : g ∘ Complex.conjCLE =ᶠ[𝓝 z] Complex.conjCLE ∘ g :=
    (Metric.isOpen_ball.eventually_mem hz').mono fun u hu => hc u hu
  have h₁ := ((hg _ hz'').differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z
    Complex.conjCLE.hasFDerivAt
  have h₂ := Complex.conjCLE.hasFDerivAt.comp z
    ((hg _ hz').differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hid := congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) (h₁.unique (h₂.congr_of_eventuallyEq he))
  simpa using hid

theorem deriv_movePoint_ne_zero {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    {c : ℝ → ℂ} {t : ℝ} (hd : deriv c t ≠ 0) :
    deriv (movePoint z w ∘ c) t ≠ 0 := by
  rw [Function.comp_def,deriv_movePoint]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hw hz).ne') hd

end Hopkins
