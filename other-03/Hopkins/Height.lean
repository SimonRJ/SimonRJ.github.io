import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
The deterministic large-ratio step in Section 16 of Hopkins-Limit.
The analytic derivative estimate is supplied in its sixteenth power.
The ray hypothesis expresses the one intersection needed from the contour.
-/

namespace Hopkins
open Filter Topology

/-- The derivative bound with exponent −9/16, after taking the sixteenth power,
forces the weighted distance of selected points to the circle to vanish. -/
theorem weighted_radial_limit {r : ℕ → ℝ} {C : ℝ}
    (hr : ∀ᶠ q : ℕ in atTop, r q ≤ 1)
    (hb : ∀ᶠ q : ℕ in atTop, (q : ℝ)^16 * (1 - r q)^9 ≤ C) :
    Tendsto (fun q : ℕ => (q : ℝ) * (1 - r q)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hr] with q hq
    exact ha.trans_le (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq))
  · intro ε hε
    have hg : ∀ᶠ q : ℕ in atTop, C / ε^9 < (q : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [hr, hb, hg, eventually_ge_atTop 1] with q hq hbound hlarge hq1
    have hone : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    by_contra! hsmall
    apply (not_le_of_gt ((div_lt_iff₀ (pow_pos hε 9)).mp hlarge))
    calc
      (q : ℝ) * ε^9 ≤ (q : ℝ) * ((q : ℝ) * (1 - r q))^9 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hsmall _) (Nat.cast_nonneg _)
      _ = (q : ℝ)^10 * (1 - r q)^9 := by rw [mul_pow, ← mul_assoc, ← pow_succ']
      _ ≤ (q : ℝ)^16 * (1 - r q)^9 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hone (by decide))
          (pow_nonneg (sub_nonneg.mpr hq) _)
      _ ≤ C := hbound

/-- The linear radial cost already gives the required lower height on any ray.
Only continuity of the restriction to that closed ray is needed. -/
theorem ray_height_lower {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    {b : ℝ} (hb : b < g 1) :
    ∀ᶠ q : ℕ in atTop, ∀ r ∈ Set.Icc (0 : ℝ) 1, b < g r + q * (1 - r) := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨δ, hδ, hc⟩ :=
    Metric.continuousWithinAt_iff.mp (hg 1 h1) (g 1 - b) (sub_pos.mpr hb)
  obtain ⟨s, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, h1⟩ hg
  have hlarge : ∀ᶠ q : ℕ in atTop, (b - g s) / δ < (q : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hlarge] with q hq
  intro r hr
  by_cases hnear : 1 - r < δ
  · have hd : dist r 1 < δ := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.2)]
      exact hnear
    have hdiff := hc hr hd
    rw [Real.dist_eq, abs_lt] at hdiff
    exact lt_add_of_lt_of_nonneg (by linarith [hdiff.1])
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hr.2))
  · have hlin := mul_le_mul_of_nonneg_left (le_of_not_gt hnear) (Nat.cast_nonneg (α := ℝ) q)
    have hsr : g s ≤ g r := hmin hr
    linarith [(div_lt_iff₀ hδ).mp hq]

/-- A vanishing weighted distance from inside the circle also makes the
logarithmic penalty vanish. -/
theorem radial_log_limit {r : ℕ → ℝ} (hr : ∀ᶠ q in atTop, r q ≤ 1)
    (hw : Tendsto (fun q : ℕ => (q : ℝ) * (1 - r q)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 1) ∧
      Tendsto (fun q : ℕ => (q : ℝ) * Real.log (r q)) atTop (𝓝 0) := by
  have hlow : Tendsto (fun q : ℕ => 1 - (q : ℝ) * (1 - r q)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hw
  have ht : Tendsto r atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ hr
    filter_upwards [hr, eventually_ge_atTop 1] with q hq hq1
    have hone : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith [mul_le_mul_of_nonneg_right hone (sub_nonneg.mpr hq)]
  refine ⟨ht, ?_⟩
  have hleft : Tendsto (fun q : ℕ => -((q : ℝ) * (1 - r q)) / r q) atTop (𝓝 0) := by
    simpa [Pi.div_def] using hw.neg.div ht one_ne_zero
  have hpos := ht.eventually (lt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with q hq
    calc
      -((q : ℝ) * (1 - r q)) / r q = (q : ℝ) * (1 - (r q)⁻¹) := by
        rw [div_eq_mul_inv, neg_mul_eq_neg_mul, mul_assoc, sub_mul, mul_inv_cancel₀ hq.ne',
          one_mul, neg_mul, ← mul_neg, neg_sub]
      _ ≤ (q : ℝ) * Real.log (r q) :=
        mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hq) (Nat.cast_nonneg _)
  · filter_upwards [hpos, hr] with q hq hq'
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos hq.le hq')

/-- Here h is the real part of the analytic random phase. -/
noncomputable def saddleHeight (h : ℂ → ℝ) (q : ℕ) (z : ℂ) : ℝ :=
  h z - (q : ℝ) * Real.log ‖z‖

private theorem radial_continuity {h : ℂ → ℝ} {w : ℂ}
    (hc : ContinuousOn h (Metric.closedBall 0 1)) (hw : ‖w‖ = 1) :
    ContinuousOn (fun r : ℝ => h ((r : ℂ) * w)) (Set.Icc 0 1) := by
  refine hc.comp (Complex.continuous_ofReal.mul (continuous_const (y := w))).continuousOn ?_
  intro r hr
  simp [Metric.mem_closedBall, norm_mul, hw, Complex.norm_real,
    Real.norm_of_nonneg hr.1, hr.2]

/-- The selected height dominates a point of the ray in direction w.
No continuous or measurable choice of intersection points is required. -/
theorem ray_saddle_lower {h : ℂ → ℝ} {w : ℂ} {z : ℕ → ℂ}
    (hc : ContinuousOn h (Metric.closedBall 0 1)) (hw : ‖w‖ = 1)
    (hray : ∀ᶠ q in atTop, ∃ r ∈ Set.Ioc (0 : ℝ) 1,
      saddleHeight h q ((r : ℂ) * w) ≤ saddleHeight h q (z q)) :
    ∀ b < h w, ∀ᶠ q in atTop, b < saddleHeight h q (z q) := by
  intro b hb
  have hbw : b < h (((1 : ℝ) : ℂ) * w) := by simpa using hb
  filter_upwards [hray, ray_height_lower (radial_continuity hc hw) hbw] with q hq hlow
  obtain ⟨r, hr, hcomp⟩ := hq
  apply lt_of_lt_of_le _ hcomp
  unfold saddleHeight
  rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hlin := hlow r ⟨hr.1.le, hr.2⟩
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr.1)
    (Nat.cast_nonneg (α := ℝ) q)
  linarith

/-- The optional upper bound on the real part, supplied in the manuscript by
the maximum principle, gives convergence of the full saddle height. -/
theorem saddle_height_limit {h : ℂ → ℝ} {z : ℕ → ℂ} {M : ℝ}
    (hdisk : ∀ᶠ q in atTop, ‖z q‖ ≤ 1)
    (hw : Tendsto (fun q : ℕ => (q : ℝ) * (1 - ‖z q‖)) atTop (𝓝 0))
    (hlow : ∀ b < M, ∀ᶠ q in atTop, b < saddleHeight h q (z q))
    (hupper : ∀ᶠ q in atTop, h (z q) ≤ M) :
    Tendsto (fun q => saddleHeight h q (z q)) atTop (𝓝 M) := by
  refine tendsto_order.2 ⟨hlow, ?_⟩
  intro b hb
  have ht := (radial_log_limit (r := fun q => ‖z q‖) hdisk hw).2
  filter_upwards [hupper, ht.eventually (lt_mem_nhds (sub_neg.mpr hb))] with q hq hlarge
  unfold saddleHeight
  linarith

private theorem real_at_radius {z : ℂ} (hi : z.im = 0) :
    z = (‖z‖ : ℂ) * 1 ∨ z = (‖z‖ : ℂ) * (-1) := by
  have hz : z = (z.re : ℂ) := Complex.ext rfl hi
  have he : ‖z‖ = |z.re| := by
    conv => lhs; rw [hz, Complex.norm_real, Real.norm_eq_abs]
  rw [he, mul_one, mul_neg_one]
  rcases abs_choice z.re with hp | hm
  · left
    rwa [hp]
  · right
    simpa [hm] using hz

/-- A lower height estimate, the scaled radial estimate and the strict
endpoint gap exclude both real directions, even if the selected points
alternate between the two sides. -/
theorem eventual_nonreal_of_height {h : ℂ → ℝ} {z : ℕ → ℂ} {M : ℝ}
    (hc : ContinuousOn h (Metric.closedBall 0 1))
    (hgap : max (h 1) (h (-1)) < M)
    (hdisk : ∀ᶠ q in atTop, ‖z q‖ ≤ 1)
    (hw : Tendsto (fun q : ℕ => (q : ℝ) * (1 - ‖z q‖)) atTop (𝓝 0))
    (hlow : ∀ b < M, ∀ᶠ q in atTop, b < saddleHeight h q (z q)) :
    ∀ᶠ q in atTop, (z q).im ≠ 0 := by
  obtain ⟨b, hsmall, hlarge⟩ := exists_between hgap
  obtain ⟨ht, hlog⟩ := radial_log_limit (r := fun q => ‖z q‖) hdisk hw
  have hr : Tendsto (fun q => ‖z q‖) atTop (𝓝[Set.Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, hdisk.mono (fun q hq => ⟨norm_nonneg _, hq⟩)⟩
  have hends (w : ℂ) (hunit : ‖w‖ = 1) (hwb : h w < b) :
      ∀ᶠ q : ℕ in atTop, h ((‖z q‖ : ℂ) * w) - (q : ℝ) * Real.log ‖z q‖ < b := by
    have hc' := (radial_continuity hc hunit).continuousWithinAt
      (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    have hlim : Tendsto
        (fun q : ℕ => h ((‖z q‖ : ℂ) * w) - (q : ℝ) * Real.log ‖z q‖) atTop (𝓝 (h w)) := by
      simpa [Function.comp_def] using (hc'.tendsto.comp hr).sub hlog
    exact hlim.eventually (gt_mem_nhds hwb)
  filter_upwards [hlow b hlarge, hends 1 norm_one (max_lt_iff.mp hsmall).1,
    hends (-1) (by simp) (max_lt_iff.mp hsmall).2] with q hq hp hm
  intro hi
  unfold saddleHeight at hq
  rcases real_at_radius hi with he | he
  · rw [← he] at hp
    exact (not_lt_of_ge hp.le) hq
  · rw [← he] at hm
    exact (not_lt_of_ge hm.le) hq

/-- The large-ratio conclusion of Section 16. The function D supplies the
complex derivative values at the selected points. Its bound is exactly the
sixteenth power form of the Cauchy estimate with Hölder exponent 7/16.
Only one boundary point w above the real endpoints is needed. -/
theorem eventual_nonreal_of_critical {h : ℂ → ℝ} {D : ℂ → ℂ} {z : ℕ → ℂ}
    {w : ℂ} {C : ℝ}
    (hc : ContinuousOn h (Metric.closedBall 0 1))
    (hw : ‖w‖ = 1) (hgap : max (h 1) (h (-1)) < h w)
    (hdisk : ∀ᶠ q in atTop, ‖z q‖ < 1)
    (hcrit : ∀ᶠ q : ℕ in atTop, z q * D (z q) = (q : ℂ))
    (hder : ∀ᶠ q in atTop, ‖D (z q)‖^16 * (1 - ‖z q‖)^9 ≤ C)
    (hray : ∀ᶠ q in atTop, ∃ r ∈ Set.Ioc (0 : ℝ) 1,
      saddleHeight h q ((r : ℂ) * w) ≤ saddleHeight h q (z q)) :
    ∀ᶠ q in atTop, (z q).im ≠ 0 := by
  have hr := hdisk.mono (fun _ hq => hq.le)
  refine eventual_nonreal_of_height hc hgap hr (weighted_radial_limit (C := C) hr ?_)
    (ray_saddle_lower hc hw hray)
  filter_upwards [hr, hcrit, hder] with q hq hroot hbound
  have hD : (q : ℝ) ≤ ‖D (z q)‖ := by
    calc
      (q : ℝ) = ‖z q * D (z q)‖ := by rw [hroot, Complex.norm_natCast]
      _ ≤ ‖D (z q)‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hq
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 16)
    (pow_nonneg (sub_nonneg.mpr hq) 9)).trans hbound

end Hopkins
