import Hopkins.LinkTools
import Hopkins.ArcData
import Hopkins.UpperPair

/-!
# Smooth outer arcs on the regular collar

The upper semicircle in the image plane is cut at the two angular
window endpoints. Every point on the remaining arcs stays at least as
far from the critical value as the nearby endpoint, and still farther
from its conjugate. The analytic lift of the enlarged arcs therefore
retains a strict height gap.
-/
noncomputable section
namespace Hopkins
open Set Metric Filter Topology
open scoped ComplexConjugate

variable {g φ χ : ℂ → ℂ} {q : ℕ} {R S θ δ ε : ℝ} {v : ℂ}

private def argArc (v : ℂ) (t : ℝ) := windowArg v (t - v.arg)

private theorem argArc_eq (hv : v ∈ sphere (0:ℂ) R) (t : ℝ) :
    argArc v t = (R:ℂ) * Complex.exp ((t:ℂ) * Complex.I) := by
  have hv' : ‖v‖ = R := by simpa only [mem_sphere,dist_zero_right] using hv
  have he := Complex.norm_mul_exp_arg_mul_I v
  rw [hv'] at he
  rw [argArc,windowArg,Complex.ofReal_sub, sub_mul,Complex.exp_sub]
  conv => lhs; lhs; rw [← he]
  field_simp [Complex.exp_ne_zero]
  ring

private theorem argArc_zero (hv : v ∈ sphere (0:ℂ) R) :
    argArc v 0 = (R:ℂ) := by simp [argArc_eq hv]

private theorem argArc_pi (hv : v ∈ sphere (0:ℂ) R) :
    argArc v Real.pi = -(R:ℂ) := by simp [argArc_eq hv,Complex.exp_pi_mul_I]

private theorem argArc_sphere (hv : v ∈ sphere (0:ℂ) R) (t : ℝ) :
    argArc v t ∈ sphere (0:ℂ) R := by
  rw [mem_sphere,dist_zero_right,argArc,windowArg_norm]
  simpa only [mem_sphere,dist_zero_right] using hv

private theorem argArc_im (hR : 0 < R) (hv : v ∈ sphere (0:ℂ) R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi) : 0 ≤ (argArc v t).im := by
  rw [argArc_eq hv,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

private theorem dist_sq_window (v : ℂ) (a : ℝ) :
    dist (windowArg v a) v ^ 2 = ‖v‖^2 * (2 - 2 * Real.cos a) := by
  have hid : windowArg v a - v = v * (Complex.exp ((a:ℂ) * Complex.I) - 1) := by
    rw [windowArg,mul_sub,mul_one]
  rw [dist_eq_norm, hid, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_sub,← Complex.sq_norm (Complex.exp _),Complex.norm_exp_ofReal_mul_I,
    Complex.normSq_one,map_one,mul_one,Complex.exp_ofReal_mul_I_re]
  ring

private theorem arc_mem_core (hR : 0 < R) (hv : v ∈ sphere (0:ℂ) R) (hu : 0 < v.im)
    (hθ : 0 < θ) (hm : windowArg v θ ∈ regularCore R δ v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi) (ha : θ ≤ |t - v.arg|) :
    argArc v t ∈ regularCore R δ v := by
  have harg := Complex.arg_nonneg_iff.mpr hu.le
  have hd : |t - v.arg| ≤ Real.pi := abs_le.mpr
    ⟨by linarith [ht.1,Complex.arg_le_pi v],by linarith [ht.2]⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hθ.le hd ha
  rw [Real.cos_abs] at hc
  have hw : dist (windowArg v θ) v ≤ dist (argArc v t) v := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, argArc,dist_sq_window,dist_sq_window]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (sq_nonneg _)
  have hd' : dist (argArc v t) v ≤ dist (argArc v t) (conj v) := by
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm,dist_eq_norm,
      Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im]
    linarith only [mul_nonneg (argArc_im hR hv ht) hu.le]
  have he : δ ≤ dist (argArc v t) v := (show δ ≤ dist (windowArg v θ) v from hm.1.2).trans hw
  exact ⟨⟨sphere_subset_closedBall (argArc_sphere hv _),he⟩,he.trans hd'⟩

private theorem arc_image (hR : 0 < R) (hv : v ∈ sphere (0:ℂ) R)
    (hq : 0 < q) (hc : RegularCollar g q R δ v φ χ ε)
    (hS : S ∈ Ioo R (R+ε)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hm : argArc v t ∈ regularCore R δ v) :
    ContDiffAt ℝ 1 (fun x => outerLift R S χ (argArc v x)) t ∧
    ArcSafe g q R (outerLift R S χ (argArc v t)) := by
  obtain ⟨hmem,hl,hn,he,_,hgap⟩ := hc.radial_lift hq hR hS (argArc_sphere hv t) hm
  refine ⟨?_,⟨norm_pos_iff.mpr hn,hl⟩,?_,hgap⟩
  · let f (x : ℝ) := ((S/R:ℝ):ℂ) * argArc v x
    have hd : ContDiffAt ℝ 1 f t := by
      have hcast : ContDiffAt ℝ 1 (fun a : ℝ => (a:ℂ)) t :=
        Complex.ofRealCLM.contDiff.contDiffAt
      unfold f
      simp only [argArc_eq hv]
      exact contDiffAt_const.mul
        (contDiffAt_const.mul ((hcast.mul contDiffAt_const).cexp))
    have ha : AnalyticAt ℂ χ (f t) := hc.analytic _ hmem
    exact (ha.restrictScalars (𝕜 := ℝ)).contDiffAt.comp t hd
  · rw [outerLift, he,Complex.im_ofReal_mul]
    exact mul_nonneg (div_nonneg (hR.trans hS.1).le hR.le) (argArc_im hR hv ht)

private theorem link_interval {P : ℂ → Prop} {a b : ℝ} (f : ℝ → ℂ) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 f t ∧ P (f t)) :
    SmoothLink P (f a) (f b) := by
  let p := fun x : ℝ => a + (b-a)*x
  have hp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : p x ∈ Icc a b := by
    unfold p
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) hx.1),
      by linarith only [mul_le_of_le_one_right (sub_nonneg.mpr hab) hx.2]⟩
  have hd : ContDiff ℝ 1 p := contDiff_const.add (contDiff_const.mul contDiff_id)
  have h := smooth_link P (f ∘ p)
    (fun x hx => (hf _ (hp x hx)).1.comp x hd.contDiffAt)
    (fun x hx => (hf _ (hp x hx)).2)
  simpa only [Function.comp_apply,p,mul_zero,mul_one,add_zero,add_sub_cancel] using h

/-- The two ends of the outer lift over the upper semicircle. -/
theorem outer_arcs (hq : 0 < q) (hR : 0 < R) (hv : v ∈ sphere (0:ℂ) R)
    (hu : 0 < v.im) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ (δ ε : ℝ) (χ : ℂ → ℂ),
      RegularCollar g q R δ v φ χ ε →
      windowArg v (-θ) ∈ regularCore R δ v → windowArg v θ ∈ regularCore R δ v →
      ∀ᶠ S in 𝓝[>] R, OuterEnds g q R
        (outerLift R S χ (windowArg v (-θ))) (outerLift R S χ (windowArg v θ)) := by
  have harg : 0 < v.arg :=
    lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hu.le)
      (fun he => hu.ne' (Complex.arg_eq_zero_iff.mp he.symm).2)
  have harg' : v.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi v) (fun he => hu.ne' (Complex.arg_eq_pi_iff.mp he).2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds harg),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr harg'))] with θ hθ hleft hright
  change 0 < θ at hθ
  change θ < v.arg at hleft
  change θ < Real.pi - v.arg at hright
  intro δ ε χ hc _ hm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_add_of_pos_right _ hc.positive))] with S hS hS'
  have hs : S ∈ Ioo R (R+ε) := ⟨hS,hS'⟩
  have h0 : 0 ≤ v.arg - θ := sub_nonneg.mpr hleft.le
  have hπ : v.arg + θ ≤ Real.pi := by linarith only [hright]
  have hl {t : ℝ} (ht : t ∈ Icc 0 (v.arg - θ)) :
      t ∈ Icc (0:ℝ) Real.pi ∧ argArc v t ∈ regularCore R δ v := by
    have hb : t ∈ Icc (0:ℝ) Real.pi := ⟨ht.1,by linarith only [ht.2,harg',hθ]⟩
    exact ⟨hb,arc_mem_core hR hv hu hθ hm hb
      ((show θ ≤ -(t-v.arg) by linarith only [ht.2]).trans (neg_le_abs _))⟩
  have hr {t : ℝ} (ht : t ∈ Icc (v.arg + θ) Real.pi) :
      t ∈ Icc (0:ℝ) Real.pi ∧ argArc v t ∈ regularCore R δ v := by
    have hb : t ∈ Icc (0:ℝ) Real.pi := ⟨by linarith only [ht.1,harg,hθ],ht.2⟩
    exact ⟨hb,arc_mem_core hR hv hu hθ hm hb
      ((show θ ≤ t-v.arg by linarith only [ht.1]).trans (le_abs_self _))⟩
  let f := fun t => outerLift R S χ (argArc v t)
  have left := link_interval (P := ArcSafe g q R) f h0
    (fun _ ht => arc_image hR hv hq hc hs (hl ht).1 (hl ht).2)
  have right := link_interval (P := ArcSafe g q R) f hπ
    (fun _ ht => arc_image hR hv hq hc hs (hr ht).1 (hr ht).2)
  have ha : f (v.arg - θ) = outerLift R S χ (windowArg v (-θ)) := by
    unfold f argArc
    rw [show v.arg - θ - v.arg = -θ by ring]
  have hb : f (v.arg + θ) = outerLift R S χ (windowArg v θ) := by
    unfold f argArc
    rw [add_sub_cancel_left]
  rw [ha] at left
  rw [hb] at right
  have e₀ : ((S/R:ℝ):ℂ) * argArc v 0 = (S:ℂ) := by
    rw [argArc_zero hv, ← Complex.ofReal_mul,div_mul_cancel₀ _ hR.ne']
  have eπ : ((S/R:ℝ):ℂ) * argArc v Real.pi = -(S:ℂ) := by
    rw [argArc_pi hv, mul_neg,← Complex.ofReal_mul,div_mul_cancel₀ _ hR.ne']
  have hm₀ := (hc.radial_lift hq hR hs (argArc_sphere hv _) (hl (left_mem_Icc.mpr h0)).2).1
  have hmπ := (hc.radial_lift hq hR hs (argArc_sphere hv _) (hr (right_mem_Icc.mpr hπ)).2).1
  rw [e₀] at hm₀
  rw [eπ] at hmπ
  refine ⟨f 0, f Real.pi, ?_,?_,?_,?_,left,right⟩
  · unfold f outerLift
    rw [e₀]
    exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.conj_ofReal] using (hc.symm _ hm₀).symm)
  · unfold f outerLift
    rw [eπ]
    exact Complex.conj_eq_iff_im.mp (by simpa only [map_neg,Complex.conj_ofReal] using (hc.symm _ hmπ).symm)
  · unfold f outerLift
    rw [e₀,hc.inverse _ hm₀,Complex.ofReal_re]
    exact hR.trans hs.1
  · unfold f outerLift
    rw [eπ,hc.inverse _ hmπ,Complex.neg_re,Complex.ofReal_re]
    exact neg_neg_of_pos (hR.trans hs.1)

end Hopkins
