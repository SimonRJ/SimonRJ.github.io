import Hopkins.Contour
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-! Stationarity of the real height at complex critical points. -/
namespace Hopkins
open Complex

theorem cost_critical_deriv {G : ℂ → ℂ} {z : ℂ} {q : ℕ}
    (hg : AnalyticAt ℂ G z) (hq : 0 < q) (hc : z * deriv G z = (q:ℂ)) :
    HasFDerivAt (cost G q) (0 : ℂ →L[ℝ] ℝ) z := by
  have hz : z ≠ 0 := by
    intro he
    have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    exact hn (hc.symm.trans (by rw [he, zero_mul]))
  have he : deriv G z = (q : ℂ) / z := (eq_div_iff hz).mpr ((mul_comm _ _).trans hc)
  have hs : normSq z ≠ 0 := by rw [normSq_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hd := reCLM.hasFDerivAt.comp z
    (hg.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hr := reCLM.hasFDerivAt (x := z)
  have hi := imCLM.hasFDerivAt (x := z)
  have hn : HasFDerivAt (fun w : ℂ => normSq w) _ z := (hr.mul hr).add (hi.mul hi)
  have hl := (hn.log hs).const_mul ((q:ℝ) / 2)
  have hl' : (fun w : ℂ => ((q:ℝ)/2) * Real.log (normSq w)) =
      (fun w : ℂ => (q:ℝ) * Real.log ‖w‖) := by
    funext w
    rw [normSq_eq_norm_sq,Real.log_pow]
    push_cast
    ring
  rw [hl'] at hl
  convert hd.sub hl using 1
  ext w
  simp [he,Complex.mul_re,Complex.div_re,Complex.div_im]
  field_simp
  ring

end Hopkins
