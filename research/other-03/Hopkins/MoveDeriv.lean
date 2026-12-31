import Hopkins.MovePoint
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! First and second derivatives along the deformed curve. -/
namespace Hopkins
open Filter Topology

theorem deriv_movePoint (z w : ℂ) (c : ℝ → ℂ) :
    deriv (fun s => movePoint z w (c s)) =
      fun s => ((w.im / z.im : ℝ):ℂ) * deriv c s := by
  unfold movePoint
  rw [deriv_add_const',deriv_const_mul_field']

theorem movePoint_c2 {z : ℂ} (hz : 0 < z.im) {w : ℕ → ℂ}
    (hw : Tendsto w atTop (𝓝 z)) {c : ℝ → ℂ} {t : ℝ} (hc : ContDiffAt ℝ 2 c t) :
    let f := fun i s => movePoint z (w i) (c s)
    (∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, ContDiffAt ℝ 2 (f p.1) p.2) ∧
    Tendsto (fun p : ℕ × ℝ => f p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (c t)) ∧
    Tendsto (fun p : ℕ × ℝ => deriv (f p.1) p.2) (atTop ×ˢ 𝓝 t) (𝓝 (deriv c t)) ∧
    Tendsto (fun p : ℕ × ℝ => deriv (deriv (f p.1)) p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (deriv (deriv c) t)) := by
  have ha : Tendsto (fun i => (( (w i).im / z.im : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Complex.continuous_im.continuousAt.tendsto.comp hw).div_const z.im)
    simpa only [Function.comp_def,div_self hz.ne',Complex.ofReal_one] using h
  have hd : ContDiffAt ℝ 1 (deriv c) t :=
    (hc.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have he : ContDiffAt ℝ 0 (deriv (deriv c)) t :=
    (hd.fderiv_right (m := 0) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hmul (d : ℝ → ℂ) (h : ContinuousAt d t) :
      Tendsto (fun p : ℕ × ℝ => ((((w p.1).im / z.im) : ℝ):ℂ) * d p.2)
        (atTop ×ˢ 𝓝 t) (𝓝 (d t)) := by
    simpa only [Function.comp_def,one_mul] using
      (ha.comp (tendsto_fst (g := 𝓝 t))).mul (h.tendsto.comp tendsto_snd)
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [tendsto_snd.eventually (hc.eventually (by norm_num))] with p hp
    exact contDiffAt_movePoint hp z (w p.1)
  · exact tendsto_movePoint hz (hw.comp tendsto_fst) (hc.continuousAt.tendsto.comp tendsto_snd)
  · simp only [deriv_movePoint]
    exact hmul _ hd.continuousAt
  · simp only [deriv_movePoint,deriv_const_mul_field']
    exact hmul _ he.continuousAt

end Hopkins
