import Hopkins.Height
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp

/-!
# Boundary continuity suffices for the weighted derivative limit

The real part alone is assumed to extend continuously to the closed
disk. A fractional linear transform converts a local upper bound on
its increment to a bound on the norm of a holomorphic function. Applying
Cauchy's estimate to that function avoids imposing a Hölder rate.
-/

namespace Hopkins
open Filter Topology Metric

private theorem mobius_den {u : ℂ} {η : ℝ} (hη : 0 < η) (hu : u.re ≤ η) :
    ((2 * η : ℝ) : ℂ) - u ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  rw [Complex.sub_re,Complex.ofReal_re,Complex.zero_re] at he
  linarith

private theorem mobius_bound {u : ℂ} {η : ℝ} (hη : 0 < η) (hu : u.re ≤ η) :
    ‖u / (((2 * η : ℝ) : ℂ) - u)‖ ≤ 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.mpr (mobius_den hη hu))]
  have hsq : ‖u‖^2 ≤ ‖((2 * η : ℝ) : ℂ) - u‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hu)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Local gradient estimate based only on a one-sided bound for the
real part in an open disk. -/
theorem real_part_slope {g : ℂ → ℂ} {z : ℂ} {d η : ℝ} (hd : 0 < d) (hη : 0 < η)
    (hg : DifferentiableOn ℂ g (ball z d))
    (hu : ∀ w ∈ ball z d, (g w - g z).re ≤ η) :
    ‖deriv g z‖ * d ≤ 4 * η := by
  let K : ℂ := ((2 * η : ℝ) : ℂ)
  let D := fun w => g w - g z
  let F := fun w => D w / (K - D w)
  have hK : K ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : (2:ℝ)*η ≠ 0)
  have hD : DifferentiableOn ℂ D (ball z d) := hg.sub (differentiableOn_const _)
  have hF : DifferentiableOn ℂ F (ball z d) :=
    hD.div ((differentiableOn_const _).sub hD) fun w hw => mobius_den hη (hu w hw)
  have hDz : HasDerivAt D (deriv g z) z :=
    ((hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hd))).hasDerivAt).sub_const _
  have he : deriv F z = deriv g z / K := by
    have hr := hDz.div (hDz.const_sub K) (show K - D z ≠ 0 by simpa [D] using hK)
    change deriv (fun w => D w / (K - D w)) z = _
    rw [hr.deriv]
    simp only [D, sub_self, sub_zero, zero_mul]
    field_simp
    rw [pow_two,mul_assoc]
  have hr : 0 < d / 2 := half_pos hd
  have hsub : closedBall z (d/2) ⊆ ball z d := closedBall_subset_ball (half_lt_self hd)
  have hc : ‖Complex.cderiv (d/2) F z‖ ≤ 1 / (d/2) :=
    Complex.norm_cderiv_le hr fun w hw =>
      mobius_bound hη (hu w (hsub (sphere_subset_closedBall hw)))
  rw [Complex.cderiv_eq_deriv isOpen_ball hF hr hsub, he, norm_div,
    show ‖K‖ = 2*η by rw [show K = ((2*η:ℝ):ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]] at hc
  linarith only [(div_le_div_iff₀ (show 0 < (2:ℝ) * η by positivity) hr).mp hc]

/-- The scaled radial penalty goes to zero along any critical sequence.
No modulus of continuity for the boundary values is required. -/
theorem boundary_weighted {g : ℂ → ℂ} {H : ℂ → ℝ} {z : ℕ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hc : ContinuousOn H (closedBall 0 1))
    (hH : ∀ w, ‖w‖ < 1 → H w = (g w).re)
    (hdisk : ∀ᶠ q in atTop, ‖z q‖ < 1)
    (hcrit : ∀ᶠ q in atTop, z q * deriv g (z q) = (q : ℂ)) :
    Tendsto (fun q : ℕ => (q : ℝ) * (1 - ‖z q‖)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hdisk] with q hq
    exact ha.trans_le (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq.le))
  intro ε hε
  have hη : 0 < ε / 8 := by positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hc) (ε/8) hη
  have large : ∀ᶠ q : ℕ in atTop, ε / δ < (q : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [large,hdisk,hcrit] with q hq hz hroot
  let d := min (1 - ‖z q‖) δ
  have hd : 0 < d := lt_min (sub_pos.mpr hz) hδ
  have sub : ball (z q) d ⊆ ball 0 1 := by
    intro w hw
    have hw' := mem_ball.mp hw
    apply mem_ball_zero_iff.mpr
    have h := norm_le_norm_add_norm_sub (z q) w
    rw [← dist_eq_norm, dist_comm] at h
    linarith only [h,hw',show d ≤ 1 - ‖z q‖ from min_le_left _ _]
  have hu (w : ℂ) (hw : w ∈ ball (z q) d) : (g w - g (z q)).re ≤ ε / 8 := by
    have hw' := mem_ball_zero_iff.mp (sub hw)
    have h := hmod w (ball_subset_closedBall (sub hw)) (z q)
      (ball_subset_closedBall (mem_ball_zero_iff.mpr hz))
      ((mem_ball.mp hw).trans_le (min_le_right _ _))
    rw [hH _ hw',hH _ hz,Real.dist_eq,abs_lt] at h
    exact h.2.le
  have est := real_part_slope hd hη (hg.differentiableOn.mono sub) hu
  have hder : (q : ℝ) ≤ ‖deriv g (z q)‖ := by
    calc
      (q : ℝ) = ‖z q * deriv g (z q)‖ := by rw [hroot,Complex.norm_natCast]
      _ ≤ _ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hz.le
  have hs : (q : ℝ) * d < ε :=
    (mul_le_mul_of_nonneg_right hder hd.le).trans_lt
      (est.trans_lt (by linarith only [hε]))
  by_cases hnear : 1 - ‖z q‖ ≤ δ
  · rwa [show d = 1 - ‖z q‖ from min_eq_left hnear] at hs
  rw [show d = δ from min_eq_right (le_of_not_ge hnear)] at hs
  exact (not_lt_of_ge ((div_lt_iff₀ hδ).mp hq).le hs).elim

/-- A boundary gap and the height comparison along one ray suffice to
exclude both real directions for all large ratios. -/
theorem eventual_nonreal_of_continuity {g : ℂ → ℂ} {H : ℂ → ℝ} {z : ℕ → ℂ} {w : ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hc : ContinuousOn H (closedBall 0 1))
    (hH : ∀ w, ‖w‖ < 1 → H w = (g w).re)
    (hw : ‖w‖ = 1) (hgap : max (H 1) (H (-1)) < H w)
    (hdisk : ∀ᶠ q in atTop, ‖z q‖ < 1)
    (hcrit : ∀ᶠ q in atTop, z q * deriv g (z q) = (q : ℂ))
    (hray : ∀ᶠ q in atTop, ∃ r ∈ Set.Ioc (0 : ℝ) 1,
      saddleHeight H q ((r : ℂ) * w) ≤ saddleHeight H q (z q)) :
    ∀ᶠ q in atTop, (z q).im ≠ 0 :=
  eventual_nonreal_of_height hc hgap (hdisk.mono fun _ h => h.le)
    (boundary_weighted hg hc hH hdisk hcrit) (ray_saddle_lower hc hw hray)

end Hopkins
