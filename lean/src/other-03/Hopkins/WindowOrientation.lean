import Hopkins.SaddleChart
import Hopkins.RegularCollar

/-!
# How the two sides of a critical window lift

In the logarithmic image plane, connect the arguments −iθ and +iθ
by the inward parabola θ(t²−1)+iθt. Its lift stays in the Morse chart
and has coordinate with nonvanishing real part. The two endpoints
therefore have opposite imaginary signs. Continuity of the regular
collar preserves these signs upon a sufficiently small enlargement.
-/
noncomputable section
namespace Hopkins
open Set Filter Topology Metric
open scoped ComplexConjugate

private def bow (θ t : ℝ) : ℂ := ⟨θ*(t^2-1),θ*t⟩

private theorem bow_cont (θ : ℝ) : Continuous (bow θ) := by
  have he : bow θ = fun t => ((θ*(t^2-1):ℝ):ℂ) + ((θ*t:ℝ):ℂ)*Complex.I := by
    funext t; apply Complex.ext <;> simp only [bow,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im] <;> simp
  rw [he]
  fun_prop

private theorem bow_bound {θ t : ℝ} (hθ : 0 < θ) (ht : t ∈ Icc (-1:ℝ) 1) :
    (bow θ t).re ≤ 0 ∧ ‖bow θ t‖ ≤ 2*θ := by
  have h₁ : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr h₁)
  refine ⟨h₂,?_⟩
  apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
  change |θ*(t^2-1)| + |θ*t| ≤ _
  rw [abs_of_nonpos h₂,abs_mul,abs_of_pos hθ]
  have h₃ : |t| ≤ 1 := abs_le.mpr ht
  nlinarith [mul_le_mul_of_nonneg_left h₃ hθ.le,mul_nonneg hθ.le (sq_nonneg t)]

private theorem opposite_bow {θ : ℝ} (hp : 0 < θ) {P : ℝ → ℂ}
    (hc : ContinuousOn P (Icc (-1:ℝ) 1))
    (he : ∀ t ∈ Icc (-1:ℝ) 1, -(P t ^ 2) = bow θ t) :
    (P (-1)).im * (P 1).im < 0 := by
  have hn (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : (P t).re ≠ 0 := by
    intro h
    have h₁ := congrArg Complex.im (he t ht)
    have h₂ := congrArg Complex.re (he t ht)
    simp [sq, Complex.mul_im, Complex.mul_re, h, bow] at h₁ h₂
    have hz : t = 0 := by simpa [hp.ne'] using h₁
    rw [hz] at h₂
    nlinarith [sq_nonneg (P 0).im]
  have hleft : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := left_mem_Icc.mpr (by norm_num)
  have hright : (1:ℝ) ∈ Icc (-1:ℝ) 1 := right_mem_Icc.mpr (by norm_num)
  have nozero {a b : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
      (hl : (P a).re ≤ 0) (hr : 0 ≤ (P b).re) : False := by
    obtain ⟨t,ht,ht'⟩ := isPreconnected_Icc.intermediate_value ha hb
      (Complex.continuous_re.comp_continuousOn hc) (show 0 ∈ Icc (P a).re (P b).re from ⟨hl,hr⟩)
    exact hn t ht ht'
  have hpn : 0 < (P (-1)).re * (P 1).re := by
    rcases lt_or_gt_of_ne (hn _ hleft) with h|h
    · exact mul_pos_of_neg_of_neg h (lt_of_not_ge (nozero hleft hright h.le))
    · exact mul_pos h (lt_of_not_ge (fun hh => nozero hright hleft hh h.le))
  have h₁ := congrArg Complex.im (he _ hleft)
  have h₂ := congrArg Complex.im (he _ hright)
  simp only [sq, Complex.neg_im,Complex.mul_im,bow] at h₁ h₂
  have el : (P (-1)).re * (P (-1)).im = θ / 2 := by linarith only [h₁]
  have er : (P 1).re * (P 1).im = -(θ / 2) := by linarith only [h₂]
  rw [← mul_lt_mul_left hpn, mul_zero, mul_mul_mul_comm,el,er]
  exact mul_neg_of_pos_of_neg (half_pos hp) (neg_neg_of_pos (half_pos hp))

variable {g ψ φ X U χ : ℂ → ℂ} {R D δ ε : ℝ} {q : ℕ} {v : ℂ}

/-- The boundary endpoints of a symmetric angular window. -/
def windowArg (v : ℂ) (θ : ℝ) : ℂ := v * Complex.exp ((θ:ℂ) * Complex.I)

theorem windowArg_norm (v : ℂ) (θ : ℝ) : ‖windowArg v θ‖ = ‖v‖ := by
  rw [windowArg,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

private theorem windowArg_zero (v : ℂ) : windowArg v 0 = v := by simp [windowArg]

private theorem windowArg_cont (v : ℂ) : Continuous (windowArg v) := by
  unfold windowArg
  fun_prop

private theorem local_chart_lift
    (hR : 0 < R) (hcont : ContinuousOn φ (closedBall 0 R))
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    (hv : v ∈ sphere (0:ℂ) R) (hc : SaddleData g q (φ v) X U D) :
    ∃ r > 0, ∀ x : ℂ, ‖x‖ < r → x.re ≤ 0 →
      let y := v * Complex.exp x
      y ∈ closedBall (0:ℂ) R ∧ AnalyticAt ℂ X (φ y) ∧ X (φ y) ∈ ball (0:ℂ) D ∧
      U (X (φ y)) = φ y ∧ -(X (φ y) ^ 2) = x ∧
      ∀ᶠ a in 𝓝 (φ y), X a ∈ ball (0:ℂ) D ∧ U (X a) = a := by
  let S := {x : ℂ | x.re ≤ 0}
  let A := fun x : ℂ => v * Complex.exp x
  have hv' : ‖v‖ = R := by simpa only [mem_sphere,dist_zero_right] using hv
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hv'.symm ▸ hR)
  have hm : MapsTo A S (closedBall (0:ℂ) R) := by
    intro x hx
    rw [mem_closedBall_zero_iff,show A x = v * Complex.exp x from rfl,
      norm_mul,hv',Complex.norm_exp]
    exact mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.mpr hx)
  have ha : Tendsto A (𝓝[S] 0) (𝓝[closedBall 0 R] v) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h : Continuous A := continuous_const.mul Complex.continuous_exp
    have hv₀ : A 0 = v := by simp [A]
    exact ⟨hv₀ ▸ h.continuousAt.continuousWithinAt.tendsto,
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono (fun _ hx => hm hx)⟩
  have hp := (hcont _ (sphere_subset_closedBall hv)).tendsto.comp ha
  have ht := hc.coordinate.continuousAt.tendsto
  rw [hc.centre] at ht
  have hn : ∀ᶠ a in 𝓝 (φ v), X a ∈ ball (0:ℂ) D ∧ U (X a) = a :=
    (ht.eventually (ball_mem_nhds _ hc.radius)).and hc.left_inv
  have hlog : ∀ᶠ x : ℂ in 𝓝 0, Complex.log (Complex.exp x) = x := by
    filter_upwards [ball_mem_nhds (0:ℂ) Real.pi_pos] with x hx
    have hi := abs_lt.mp ((Complex.abs_im_le_norm x).trans_lt (mem_ball_zero_iff.mp hx))
    exact Complex.log_exp hi.1 hi.2.le
  have hsmall : ∀ᶠ a : ℂ in 𝓝 (φ v), Complex.log (Complex.exp (-(X a ^ 2))) = -(X a ^ 2) := by
    have h : Tendsto (fun a => -(X a ^ 2)) (𝓝 (φ v)) (𝓝 0) := by simpa using (ht.pow 2).neg
    exact h.eventually hlog
  have hr := ((hp.eventually (hc.coordinate.eventually_analyticAt.and
    (hn.and ((eventually_eventually_nhds.mpr hn).and hsmall)))).and
    (hlog.filter_mono nhdsWithin_le_nhds))
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhdsWithin_iff.mp hr
  refine ⟨r,hr',?_⟩
  intro x hx hxr
  obtain ⟨⟨h₁,⟨h₂,h₃⟩,h₄,h₅⟩,h₆⟩ := hb (show x ∈ ball 0 r ∩ S from
    ⟨mem_ball_zero_iff.mpr hx,hxr⟩)
  refine ⟨hm hxr,h₁,h₂,h₃,?_,h₄⟩
  have hact := hc.normal _ h₂
  rw [he _ (sphere_subset_closedBall hv),h₃,Function.comp_apply,he _ (hm hxr)] at hact
  have heq : Complex.exp x = Complex.exp (-(X (φ (A x)) ^ 2)) :=
    mul_left_cancel₀ hv0 hact
  exact (h₅.symm.trans (congrArg Complex.log heq.symm)).trans h₆

private def WindowReady (X U : ℂ → ℂ) (D : ℝ) (z : ℂ) : Prop :=
  AnalyticAt ℂ X z ∧ (∀ᶠ a in 𝓝 z, X a ∈ ball (0:ℂ) D ∧ U (X a) = a)

private theorem window_lift_sign (hR : 0 < R) (hcont : ContinuousOn φ (closedBall 0 R))
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    (hv : v ∈ sphere (0:ℂ) R) (hc : SaddleData g q (φ v) X U D) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ),
      WindowReady X U D (φ (windowArg v (-θ))) ∧ WindowReady X U D (φ (windowArg v θ)) ∧
      (X (φ (windowArg v (-θ)))).im * (X (φ (windowArg v θ))).im < 0 := by
  obtain ⟨r,hr,h⟩ := local_chart_lift hR hcont he hv hc
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hr))] with θ hθ hθ'
  change 0 < θ at hθ
  change θ < r/2 at hθ'
  let B := fun t => v * Complex.exp (bow θ t)
  have hB (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :=
    h (bow θ t) ((bow_bound hθ ht).2.trans_lt (by linarith only [hθ'])) (bow_bound hθ ht).1
  have hb : Continuous B := continuous_const.mul (Complex.continuous_exp.comp (bow_cont θ))
  have hf : ContinuousOn (φ ∘ B) (Icc (-1:ℝ) 1) :=
    hcont.comp hb.continuousOn (fun t ht => (hB t ht).1)
  have hX : ContinuousOn (X ∘ φ ∘ B) (Icc (-1:ℝ) 1) := by
    intro t ht
    exact ((hB t ht).2.1.continuousAt.comp_continuousWithinAt (f := φ ∘ B) (hf t ht))
  have hP := opposite_bow hθ hX (fun t ht => (hB t ht).2.2.2.2.1)
  have he₁ : windowArg v (-θ) = B (-1) := by
    have eq₁ : ((-θ:ℝ):ℂ) * Complex.I = bow θ (-1) := by
      apply Complex.ext <;> simp [bow]
    rw [windowArg,eq₁]
  have he₂ : windowArg v θ = B 1 := by
    have eq₂ : (θ:ℂ) * Complex.I = bow θ 1 := by
      apply Complex.ext <;> simp [bow]
    rw [windowArg,eq₂]
  rw [he₁,he₂]
  have hready (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : WindowReady X U D (φ (B t)) :=
    ⟨(hB t ht).2.1,(hB t ht).2.2.2.2.2⟩
  exact ⟨hready _ (left_mem_Icc.mpr (by norm_num)),hready _ (right_mem_Icc.mpr (by norm_num)),hP⟩

private theorem window_coord_ne (v : ℂ) (hv : v ≠ 0) (him : v.im ≠ 0) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ),
      windowArg v θ ≠ v ∧ windowArg v θ ≠ conj v ∧
      windowArg v (-θ) ≠ v ∧ windowArg v (-θ) ≠ conj v := by
  have ht : Tendsto (windowArg v) (𝓝 0) (𝓝 v) := by
    simpa only [windowArg_zero] using ((windowArg_cont v).tendsto 0)
  have hn : v ≠ conj v := Ne.symm (Complex.conj_eq_iff_im.not.mpr him)
  have ht' : Tendsto (fun x => windowArg v (-x)) (𝓝 0) (𝓝 v) :=
    ht.comp (by simpa only [neg_zero] using (tendsto_id (x := 𝓝 (0:ℝ))).neg)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds Real.pi_pos), (ht.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
    (ht'.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with θ hθ hθ' h₁ h₂
  change 0 < θ at hθ
  change θ < Real.pi at hθ'
  have hne (a : ℝ) (ha : Real.sin a ≠ 0) : windowArg v a ≠ v := by
    intro he
    have eq : Complex.exp ((a:ℂ)*Complex.I) = 1 :=
      mul_left_cancel₀ hv (he.trans (mul_one v).symm)
    exact ha ((Complex.exp_ofReal_mul_I_im a).symm.trans (congrArg Complex.im eq))
  exact ⟨hne _ (Real.sin_pos_of_pos_of_lt_pi hθ hθ').ne',h₁,
    hne _ (Real.sin_neg_of_neg_of_neg_pi_lt (neg_neg_of_pos hθ) (neg_lt_neg hθ')).ne,h₂⟩

def outerLift (R S : ℝ) (χ : ℂ → ℂ) (u : ℂ) := χ (((S/R:ℝ):ℂ) * u)

def WindowLift (g : ℂ → ℂ) (q : ℕ) (X U : ℂ → ℂ) (D R S : ℝ) (χ : ℂ → ℂ) (u : ℂ) : Prop :=
  let z := outerLift R S χ u
  X z ∈ ball (0:ℂ) D ∧ U (X z) = z ∧
  inverseMap g q z = ((S/R:ℝ):ℂ)*u ∧ cost g q z = -(q:ℝ) * Real.log S ∧
  cost g q z < -(q:ℝ) * Real.log R

private theorem lift_limit (hR : 0 < R) (hq : 0 < q)
    (hc : RegularCollar g q R δ v φ χ ε)
    {u : ℂ} (hs : u ∈ sphere (0:ℂ) R) (hu : u ∈ regularCore R δ v)
    (hw : WindowReady X U D (φ u)) :
    Tendsto (fun S => (X (outerLift R S χ u)).im) (𝓝[>] R) (𝓝 (X (φ u)).im) ∧
    ∀ᶠ S in 𝓝[>] R, WindowLift g q X U D R S χ u := by
  have hχ := (hc.analytic u (self_subset_thickening hc.positive _ hu)).continuousAt.tendsto
  rw [hc.agrees hu] at hχ
  have h : Continuous (fun S : ℝ => ((S/R:ℝ):ℂ)*u) := by fun_prop
  have ht : Tendsto (fun S : ℝ => ((S/R:ℝ):ℂ)*u) (𝓝[>] R) (𝓝 u) := by
    simpa only [div_self hR.ne',Complex.ofReal_one,one_mul] using
      (h.continuousWithinAt (x := R) (s := Ioi R)).tendsto
  have hlim : Tendsto (fun S => outerLift R S χ u) (𝓝[>] R) (𝓝 (φ u)) := hχ.comp ht
  refine ⟨Complex.continuous_im.continuousAt.tendsto.comp
    (hw.1.continuousAt.tendsto.comp hlim),?_⟩
  filter_upwards [hlim.eventually hw.2,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_of_pos_right R hc.positive))] with S h₁ h₂ h₃
  obtain ⟨_,_,_,hin,hcost,hgap⟩ := hc.radial_lift hq hR (S := S) ⟨h₂,h₃⟩ hs hu
  exact ⟨h₁.1,h₁.2,hin,hcost,hgap⟩

/-- The two endpoint lifts can be joined through the saddle along a
vertical segment, because their Morse coordinates straddle the real axis.
The angular window is fixed before the collar enlargement is chosen. -/
theorem window_orientation (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z)) (hq : 0 < q)
    (hp : DiskBranch (inverseMap g q) ψ R) (hcont : ContinuousOn φ (closedBall 0 R))
    (heq : EqOn φ ψ (ball 0 R)) (hm : MapsTo φ (closedBall 0 R) (ball 0 1))
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    (hv : v ∈ sphere (0:ℂ) R) (hpv : SelectedPair g q R φ v)
    (hchart : SaddleData g q (φ v) X U D) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), ∃ δ > 0, ∃ ε χ, RegularCollar g q R δ v φ χ ε ∧
      windowArg v (-θ) ∈ regularCore R δ v ∧ windowArg v θ ∈ regularCore R δ v ∧
      ∀ᶠ S in 𝓝[>] R,
        WindowLift g q X U D R S χ (windowArg v (-θ)) ∧
        WindowLift g q X U D R S χ (windowArg v θ) ∧
        (X (outerLift R S χ (windowArg v (-θ)))).im *
          (X (outerLift R S χ (windowArg v θ))).im < 0 := by
  have hv' : ‖v‖ = R := by simpa only [mem_sphere,dist_zero_right] using hv
  have hv0 : v ≠ 0 := norm_pos_iff.mp (hv'.symm ▸ hp.1)
  filter_upwards [window_lift_sign hp.1 hcont he hv hchart,
    window_coord_ne v hv0 hpv.nonreal] with θ hsign hne
  have hw (a : ℝ) : windowArg v a ∈ sphere (0:ℂ) R :=
    mem_sphere.mpr (by rw [dist_zero_right,windowArg_norm,hv'])
  let d := fun a => min (dist (windowArg v a) v) (dist (windowArg v a) (conj v))
  let b := min (d (-θ)) (d θ)
  have hb : 0 < b := lt_min (lt_min (dist_pos.mpr hne.2.2.1) (dist_pos.mpr hne.2.2.2))
    (lt_min (dist_pos.mpr hne.1) (dist_pos.mpr hne.2.1))
  have hm' (a : ℝ) (h : b ≤ d a) : windowArg v a ∈ regularCore R b v :=
    ⟨⟨sphere_subset_closedBall (hw _),h.trans (min_le_left _ _)⟩,h.trans (min_le_right _ _)⟩
  have hl := hm' (-θ) (min_le_left _ _)
  have hr := hm' θ (min_le_right _ _)
  obtain ⟨e,χ,hc⟩ := hp.regular_collar hg hs hcont heq hm he hpv hb
  refine ⟨b,hb,e,χ,hc,hl,hr,?_⟩
  have h₁ := lift_limit hp.1 hq hc (hw _) hl hsign.1
  have h₂ := lift_limit hp.1 hq hc (hw _) hr hsign.2.1
  exact h₁.2.and (h₂.2.and ((h₁.1.mul h₂.1).eventually_lt_const hsign.2.2))

end Hopkins
