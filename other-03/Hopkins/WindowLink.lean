import Hopkins.ArcData
import Hopkins.StepClock
import Hopkins.LinkTools

/-!
# Joining a lifted critical window through its unique maximum

In the Morse coordinate the strict descent region is the union of two
convex cones. From either endpoint a straight segment in the same cone
reaches the imaginary axis. An exactly linear central germ joins the
two axis points through the saddle. The clock is constant beyond the
ends of its parameter interval, so all the joins have zero end speed.
-/
noncomputable section
namespace Hopkins
open Filter Set Topology Metric

private def strictCone (σ : ℝ) : Set ℂ := {v | |v.re| < σ * v.im}

private theorem strictCone_convex (σ : ℝ) : Convex ℝ (strictCone σ) := by
  let L := σ • Complex.imLm
  have he : strictCone σ = {v | 0 < (L + Complex.reLm) v} ∩
      {v | 0 < (L - Complex.reLm) v} := by
    ext v
    change |v.re| < σ * v.im ↔ 0 < σ * v.im + v.re ∧ 0 < σ * v.im - v.re
    rw [abs_lt]
    constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
  rw [he]
  exact (convex_halfSpace_gt (L + Complex.reLm).isLinear 0).inter
    (convex_halfSpace_gt (L - Complex.reLm).isLinear 0)

private theorem strictCone_descent {σ : ℝ} (hσ : |σ| = 1)
    {v : ℂ} (hv : v ∈ strictCone σ) : (v ^ 2).re < 0 := by
  have h : |v.re| < |v.im| := by
    have h' := lt_of_lt_of_le (show |v.re| < σ*v.im from hv) (le_abs_self _)
    rwa [abs_mul,hσ,one_mul] at h'
  rw [sq,Complex.mul_re,sub_neg]
  simpa only [sq] using sq_lt_sq.mpr h

private theorem strictCone_of_descent {σ : ℝ} (hσ : |σ| = 1)
    {v : ℂ} (hv : (v^2).re < 0) (hs : 0 < σ * v.im) : v ∈ strictCone σ := by
  rw [sq,Complex.mul_re,sub_neg,← sq,← sq] at hv
  change |v.re| < σ * v.im
  rw [← abs_of_pos hs,abs_mul,hσ,one_mul]
  exact sq_lt_sq.mp hv

private theorem oriented_sides {a b : ℝ} (h : a * b < 0) :
    ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * a ∧ 0 < -σ * b := by
  rcases mul_neg_iff.mp h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨1,abs_one, by simpa, by simpa⟩
  · exact ⟨-1,by simp,by simpa,by simpa⟩

private def axis (y : ℝ) := (y : ℂ) * Complex.I

private theorem axis_norm (y : ℝ) : ‖axis y‖ = |y| := by
  rw [axis,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

private theorem axis_side {σ y : ℝ} (h : 0 < σ * y) : axis y ∈ strictCone σ := by
  simpa [axis,strictCone,Complex.mul_I_re,Complex.mul_I_im] using h

variable {g X U : ℂ → ℂ} {q : ℕ} {z : ℂ} {D R ρ : ℝ}

/-- Work on a single chart disk where the image in the inverse plane
stays strictly in the upper half-plane. -/
private theorem chart_disk (hc : SaddleData g q z X U D)
    (hpos : 0 < (inverseMap g q z).im) (hg : AnalyticOnNhd ℂ g (ball 0 1)) :
    ∃ ρ ∈ Ioc (0:ℝ) D, ∀ v ∈ ball (0:ℂ) ρ, 0 < (inverseMap g q (U v)).im := by
  have hz := (hc.image 0 (mem_ball_self hc.radius)).2.2
  rw [hc.origin] at hz
  have ht := hc.analytic.continuousAt.tendsto
  rw [hc.origin] at ht
  have him := (Complex.continuous_im.tendsto _).comp
    ((inverseMap_analytic hg q z (mem_ball_zero_iff.mpr hz)).continuousAt.tendsto.comp ht)
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (him.eventually_const_lt hpos)
  exact ⟨min r D,⟨lt_min hr hc.radius,min_le_right _ _⟩,fun _ hv =>
    he (ball_subset_ball (min_le_left r D) hv)⟩

private theorem chart_safe (hq : 0 < q) (hc : SaddleData g q z X U D)
    (hh : cost g q z = -(q:ℝ) * Real.log R) (hr : ρ ≤ D)
    (him : ∀ v ∈ ball (0:ℂ) ρ, 0 < (inverseMap g q (U v)).im)
    {v : ℂ} (hv : v ∈ ball (0:ℂ) ρ) (hdown : (v^2).re < 0) :
    ArcSafe g q R (U v) := by
  have hb := ball_subset_ball hr hv
  have hi := (hc.image v hb).2
  refine ⟨⟨norm_pos_iff.mpr hi.1,hi.2⟩,(him v hv).le,?_⟩
  rw [hc.height v hb,hh]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hq) hdown)

private theorem axis_peak (hq : 0 < q) (hc : SaddleData g q z X U D)
    (hh : cost g q z = -(q:ℝ) * Real.log R) (hr : ρ ≤ D)
    (him : ∀ v ∈ ball (0:ℂ) ρ, 0 < (inverseMap g q (U v)).im)
    {y : ℝ} (hy : |y| < ρ) (hne : y ≠ 0) :
    PeakLink (ArcSafe g q R) (U (axis y)) (U (axis (-y))) U := by
  obtain ⟨H,hH,hunit,hzero,hone,hmid,hgerm⟩ := step_clock
  let v (t : ℝ) := (-2 * y) * (H t - 1/2)
  have hv : ContDiff ℝ 1 v := contDiff_const.mul (hH.sub contDiff_const)
  have ha : ContDiff ℝ 1 (fun t => axis (v t)) :=
    (Complex.ofRealCLM.contDiff.comp hv).mul contDiff_const
  have hb (t : ℝ) : axis (v t) ∈ ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff,axis_norm,show v t = (1 - 2 * H t) * y by unfold v;ring,abs_mul]
    have hn : |1 - 2 * H t| ≤ 1 := abs_le.mpr (by
      constructor <;> linarith only [(hunit t).1,(hunit t).2])
    exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans_lt hy
  refine ⟨fun t => U (axis (v t)),?_,?_,?_,?_, -2*y,
    mul_ne_zero (by norm_num) hne,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    have hu := (hc.image _ (ball_subset_ball hr (hb t))).1
    exact (hu.restrictScalars (𝕜 := ℝ)).contDiffAt.comp t ha.contDiffAt
  · intro t ht
    change U (axis (v t)) = U (axis y)
    rw [show v t = y by unfold v;rw [hzero _ ht];ring]
  · intro t ht
    change U (axis (v t)) = U (axis (-y))
    rw [show v t = -y by unfold v;rw [hone _ ht];ring]
  · intro t ht
    have hv0 : v t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hne)
      (sub_ne_zero.mpr (fun h => ht (hmid t h)))
    apply chart_safe hq hc hh hr him (hb t)
    rw [axis,mul_pow,Complex.I_sq,mul_neg_one,Complex.neg_re,← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hv0)
  · filter_upwards [hgerm] with t ht
    simp only [v,ht,axis,saddleArc]

private theorem cone_segment (hq : 0 < q) (hc : SaddleData g q z X U D)
    (hh : cost g q z = -(q:ℝ)*Real.log R) (hr : ρ ≤ D)
    (him : ∀ v ∈ ball (0:ℂ) ρ, 0 < (inverseMap g q (U v)).im)
    {σ : ℝ} (hσ : |σ| = 1) {v w : ℂ}
    (hv : v ∈ ball (0:ℂ) ρ) (hw : w ∈ ball (0:ℂ) ρ)
    (hvs : v ∈ strictCone σ) (hws : w ∈ strictCone σ) :
    SmoothLink (ArcSafe g q R) (U v) (U w) := by
  let p (t:ℝ) := (1-t) • v + t • w
  have hd : ContDiff ℝ 1 p :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have hp (t:ℝ) (ht:t ∈ Icc (0:ℝ) 1) : p t ∈ ball (0:ℂ) ρ ∩ strictCone σ :=
    ((convex_ball _ _).inter (strictCone_convex σ)) ⟨hv,hvs⟩ ⟨hw,hws⟩
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hcont (t:ℝ) (ht:t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 (U ∘ p) t := by
    have hu := (hc.image _ (ball_subset_ball hr (hp t ht).1)).1
    exact (hu.restrictScalars (𝕜 := ℝ)).contDiffAt.comp t hd.contDiffAt
  have h := smooth_link (ArcSafe g q R) (U ∘ p) hcont (fun t ht =>
    chart_safe hq hc hh hr him (hp t ht).1 (strictCone_descent hσ (hp t ht).2))
  simpa [p] using h

/-- Any sufficiently close pair on opposite sides of the lifted critical
window, below the critical height, admits a single smooth crossing with
an exactly linear local parameter through the peak. -/
theorem window_link (hq : 0 < q) (hc : SaddleData g q z X U D)
    (hh : cost g q z = -(q:ℝ)*Real.log R) (hpos : 0 < (inverseMap g q z).im)
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), cost g q p.1 < -(q:ℝ)*Real.log R →
      cost g q p.2 < -(q:ℝ)*Real.log R → (X p.1).im * (X p.2).im < 0 →
      PeakLink (ArcSafe g q R) p.1 p.2 U := by
  obtain ⟨ρ,hρ,him⟩ := chart_disk hc hpos hg
  have hT := hc.coordinate.continuousAt.tendsto
  rw [hc.centre] at hT
  have hnear : ∀ᶠ a in 𝓝 z, X a ∈ ball (0:ℂ) ρ ∧ U (X a) = a :=
    (hT.eventually (ball_mem_nhds _ hρ.1)).and hc.left_inv
  have hdown (a : ℂ) (hXa : X a ∈ ball (0:ℂ) ρ ∧ U (X a) = a)
      (hh' : cost g q a < -(q:ℝ)*Real.log R) : (X a ^ 2).re < 0 := by
    have he := hc.height (X a) (ball_subset_ball hρ.2 hXa.1)
    rw [hXa.2,hh] at he
    rw [← mul_lt_mul_left (Nat.cast_pos.mpr hq : 0 < (q:ℝ)),mul_zero]
    linarith only [hh',he]
  filter_upwards [hnear.prodMk_nhds hnear] with p hp ha hb hab
  let y := (X p.1).im
  obtain ⟨σ,hσ,hy,hz'⟩ := oriented_sides hab
  have hy' : |y| < ρ := (Complex.abs_im_le_norm _).trans_lt (mem_ball_zero_iff.mp hp.1.1)
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hy.ne'
  have hm := axis_peak hq hc hh hρ.2 him hy' hy0
  have hL := cone_segment hq hc hh hρ.2 him hσ hp.1.1
    (show axis y ∈ ball (0:ℂ) ρ by rwa [mem_ball_zero_iff,axis_norm])
    (strictCone_of_descent hσ (hdown p.1 hp.1 ha) hy) (axis_side hy)
  have hσ' : |-σ| = 1 := by rwa [abs_neg]
  have hR := cone_segment hq hc hh hρ.2 him hσ'
    (show axis (-y) ∈ ball (0:ℂ) ρ by rwa [mem_ball_zero_iff,axis_norm,abs_neg]) hp.2.1
    (axis_side (show 0 < (-σ)*(-y) by rwa [neg_mul_neg]))
    (strictCone_of_descent hσ' (hdown p.2 hp.2 hb) hz')
  rw [hp.1.2] at hL
  rw [hp.2.2] at hR
  exact hm.extend hL hR

end Hopkins
