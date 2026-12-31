import Hopkins.PhaseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A complex Taylor bound centred at a moving stationary point -/
noncomputable section
namespace Hopkins
open Metric Filter Topology

theorem tc_quad_error {G D E : ℂ → ℂ} {z w A : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hz : D z = 0)
    (h : ∀ y ∈ closedBall z ‖w-z‖, HasDerivAt G (D y) y ∧
      HasDerivAt D (E y) y ∧ ‖E y-A‖ ≤ ε) :
    ‖G w - G z - A/2*(w-z)^2‖ ≤ ε*‖w-z‖^2 := by
  let S := closedBall z ‖w-z‖
  have hS : Convex ℝ S := convex_closedBall _ _
  have h₀ : z ∈ S := mem_closedBall_self (norm_nonneg _)
  have h₁ : w ∈ S := by simp [S,mem_closedBall,dist_eq_norm]
  let D' := fun y => D y - A*(y-z)
  have hd : ∀ y ∈ S, ‖D' y‖ ≤ ε * ‖w-z‖ := by
    intro y hy
    have hdy : ∀ u ∈ S, HasDerivWithinAt D' (E u-A) S u := by
      intro u hu
      have ht := (h u hu).2.1.sub (((hasDerivAt_id' u).sub_const z).const_mul A)
      simpa only [D',mul_one] using ht.hasDerivWithinAt (s := S)
    have he := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hdy
      (fun u hu => (h u hu).2.2) h₀ hy
    rw [show D' z = 0 by simp [D',hz],sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (by
      simpa only [S,mem_closedBall,dist_eq_norm] using hy) hε)
  let F := fun y => G y - A/2*(y-z)^2
  have hf : ∀ y ∈ S, HasDerivWithinAt F (D' y) S y := by
    intro y hy
    have ht := (h y hy).1.sub ((((hasDerivAt_id' y).sub_const z).pow 2).const_mul (A/2))
    convert ht.hasDerivWithinAt (s := S) using 1
    dsimp [D']
    ring
  have he := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hf hd h₀ h₁
  rw [show F w - F z = G w - G z - A/2*(w-z)^2 by dsimp [F]; ring, mul_assoc,← sq] at he
  exact he

theorem tc_closedBall_eventual {P : ℕ → ℂ → Prop} {z w : ℕ → ℂ} {a : ℂ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 a))
    (h : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 a, P p.1 p.2) :
    ∀ᶠ i in atTop, ∀ y ∈ closedBall (z i) ‖w i-z i‖, P i y := by
  obtain ⟨U,hU,V,hV,he⟩ := eventually_prod_iff.mp h
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  have hr : Tendsto (fun i => ‖w i-z i‖ + dist (z i) a) atTop (𝓝 0) := by
    simpa using ((hw.sub hz).norm.add (hz.dist (tendsto_const_nhds (x := a))))
  filter_upwards [hU,hr.eventually_lt_const hε] with i hi hri y hy
  exact he hi (hsub (mem_ball.mpr ((dist_triangle y (z i) a).trans_lt
    ((add_le_add_right (mem_closedBall.mp hy) _).trans_lt hri))))

theorem tc_moving_taylor {G D E : ℕ → ℂ → ℂ} {z w : ℕ → ℂ} {a A X : ℂ}
    {s : ℕ → ℂ} (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 a))
    (hscale : Tendsto (fun i => s i * (w i-z i)) atTop (𝓝 X))
    (hzero : ∀ᶠ i in atTop, D i (z i) = 0)
    (h : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 a,
      HasDerivAt (G p.1) (D p.1 p.2) p.2 ∧ HasDerivAt (D p.1) (E p.1 p.2) p.2)
    (hE : Tendsto (fun p : ℕ × ℂ => E p.1 p.2) (atTop ×ˢ 𝓝 a) (𝓝 A)) :
    Tendsto (fun i => s i^2 * (G i (w i)-G i (z i))) atTop (𝓝 (A/2*X^2)) := by
  have ht : Tendsto (fun i => s i^2 * (G i (w i)-G i (z i)) -
      A/2*(s i*(w i-z i))^2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B := ‖X‖^2+1
    have hB : 0 < B := by unfold B; positivity
    have hb := (hscale.norm.pow 2).eventually_lt_const (show ‖X‖^2 < B by
      unfold B; linarith)
    have hε' := div_pos hε hB
    have hclose := hE.eventually (Metric.ball_mem_nhds A hε')
    have hball := tc_closedBall_eventual (P := fun n y =>
      HasDerivAt (G n) (D n y) y ∧ HasDerivAt (D n) (E n y) y ∧ ‖E n y-A‖ ≤ ε/B)
      hz hw (by
        filter_upwards [h,hclose] with p hp hp'
        exact ⟨hp.1,hp.2,by simpa only [dist_eq_norm] using (mem_ball.mp hp').le⟩)
    filter_upwards [hb,hball,hzero] with i hi hbi hzi
    rw [dist_zero_right,show s i^2 * (G i (w i)-G i (z i)) - A/2*(s i*(w i-z i))^2 =
      s i^2 * (G i (w i)-G i (z i)-A/2*(w i-z i)^2) by ring,norm_mul,norm_pow]
    apply (mul_le_mul_of_nonneg_left (tc_quad_error hε'.le hzi hbi) (sq_nonneg _)).trans_lt
    rw [mul_left_comm,← mul_pow,← norm_mul]
    exact (mul_lt_mul_of_pos_left hi hε').trans_eq (div_mul_cancel₀ _ hB.ne')
  simpa only [sub_add_cancel,zero_add] using ht.add ((hscale.pow 2).const_mul (A/2))
end Hopkins
