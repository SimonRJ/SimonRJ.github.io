import Hopkins.TCTaylor
import Hopkins.GaussianPair
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The complex phase on a shrinking saddle neighbourhood

This controls the argument as well as the absolute value. The logarithm
is taken only at non-real limiting centres and near them.
-/
noncomputable section
namespace Hopkins
open Metric Filter Topology

def tcLogPhase (G : ℂ → ℂ) (q : ℝ) (w : ℂ) := G w - (q:ℂ)*Complex.log w

theorem tc_saddle_log {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q : ℝ} {Q : ℕ → ℝ}
    {a X : ℂ} {s z w : ℕ → ℂ} (ha : a.im ≠ 0) (ha' : ‖a‖ < 1)
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (ball 0 1))
    (hQ : Tendsto Q atTop (𝓝 q)) (hz : Tendsto z atTop (𝓝 a))
    (hw : Tendsto w atTop (𝓝 a))
    (hscale : Tendsto (fun i => s i * (w i-z i)) atTop (𝓝 X))
    (hzero : ∀ᶠ i in atTop, z i * deriv (G i) (z i) = (Q i:ℂ)) :
    Tendsto (fun i => s i^2 *
      (tcLogPhase (G i) (Q i) (w i) - tcLogPhase (G i) (Q i) (z i))) atTop
      (𝓝 ((deriv (deriv g) a + (q:ℂ) * (a^2)⁻¹)/2*X^2)) := by
  let D := fun i y => deriv (G i) y - (Q i:ℂ)*y⁻¹
  let E := fun i y => deriv (deriv (G i)) y + (Q i:ℂ)*(y^2)⁻¹
  have hne : a ≠ 0 := by intro e; apply ha; rw [e]; rfl
  have hb : a ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr ha'
  have hs := Complex.mem_slitPlane_iff.mpr (Or.inr ha)
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 a
  have hy : Tendsto (fun p : ℕ × ℂ => p.2) l (𝓝 a) := tendsto_snd
  have hin := hy.eventually (isOpen_ball.mem_nhds hb)
  apply tc_moving_taylor (G := fun i => tcLogPhase (G i) (Q i)) (D := D) (E := E)
    hz hw hscale
  · filter_upwards [hz.eventually_ne hne,hzero] with i hi hi'
    unfold D
    rw [← hi',mul_comm (z i),mul_assoc,mul_inv_cancel₀ hi,mul_one,sub_self]
  · filter_upwards [hin,(tendsto_fst (g := 𝓝 a)).eventually hG,
        hy.eventually (Complex.isOpen_slitPlane.mem_nhds hs),hy.eventually_ne hne]
      with p hp hp' hps hpn
    have hGa := hp' _ hp
    refine ⟨hGa.differentiableAt.hasDerivAt.sub
      ((Complex.hasDerivAt_log hps).const_mul (Q p.1:ℂ)),?_⟩
    have hd := hGa.deriv.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_inv hpn).const_mul (Q p.1:ℂ))
    simpa only [D,E,mul_neg,sub_neg_eq_add] using hd
  · have hd₁ : TendstoLocallyUniformlyOn (fun i => deriv (G i)) (deriv g)
        atTop (ball 0 1) :=
      hl.deriv (hG.mono fun _ h => h.differentiableOn) isOpen_ball
    have hd₂ : TendstoLocallyUniformlyOn (fun i => deriv (deriv (G i))) (deriv (deriv g))
        atTop (ball 0 1) :=
      hd₁.deriv (hG.mono fun _ h => h.deriv.differentiableOn) isOpen_ball
    have hd : TendstoLocallyUniformlyOn (fun p : ℕ × ℂ => deriv (deriv (G p.1)))
        (deriv (deriv g)) l (ball 0 1) := by
      intro u hu x hx
      obtain ⟨S,hS,he⟩ := hd₂ u hu x hx
      exact ⟨S,hS,tendsto_fst.eventually he⟩
    have he := hd.tendsto_comp (hg.deriv.deriv.continuousOn _ hb) hb
      (tendsto_nhdsWithin_iff.mpr ⟨hy,hin⟩)
    exact he.add ((hQ.comp tendsto_fst).ofReal.mul ((hy.pow 2).inv₀ (pow_ne_zero 2 hne)))

theorem tc_saddle_exponent {a : ℂ} (ha : a ≠ 0) (g : ℂ → ℂ) (q : ℝ) (α : ℂ) (x : ℝ) :
    (deriv (deriv g) a + (q:ℂ) * (a^2)⁻¹)/2*(Complex.I*a*α*(x:ℂ))^2 =
      -(saddleBeta g q a * α^2) * (x:ℂ)^2 / 2 := by
  rw [saddleBeta,iteratedDeriv_eq_iterate,Function.iterate_succ_apply,
    Function.iterate_one,mul_pow,mul_pow,mul_pow,Complex.I_sq]
  field_simp
  ring
end Hopkins
