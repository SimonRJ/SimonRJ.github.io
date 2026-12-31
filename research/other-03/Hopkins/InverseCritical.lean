import Hopkins.InverseBoundary

/-!
# The maximal inverse selects a critical point

The continuous right inverse on the closed disk makes the analytic map
injective on a compact image. If every image point were regular, its
local injectivity would extend to an open neighborhood of that compact
image. The single inverse on this neighborhood would produce a strictly
larger disk branch. This avoids piecing together overlapping charts.
-/
namespace Hopkins
open Set Metric Filter Topology

variable {F ψ : ℂ → ℂ} {R : ℝ}

/-- No critical point can be selected by a holomorphic inverse at
an interior argument. -/
theorem DiskBranch.regular_interior (hp : DiskBranch F ψ R)
    (hF : AnalyticOnNhd ℂ F (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0:ℂ) R) :
    deriv F (ψ w) ≠ 0 := by
  have hd := (hF _ (hp.2.2.1 hw)).differentiableAt.hasDerivAt.comp w
    (hp.2.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have h : HasDerivAt id (deriv F (ψ w) * deriv ψ w) w :=
    hd.congr_of_eventuallyEq ((isOpen_ball.eventually_mem hw).mono
      (fun _ hu => (hp.2.2.2 _ hu).symm))
  have he := h.unique (hasDerivAt_id w)
  exact left_ne_zero_of_mul (he.symm ▸ one_ne_zero)

private theorem regular_inj {z : ℂ} (hF : AnalyticAt ℂ F z)
    (hz : deriv F z ≠ 0) : ∃ U ∈ 𝓝 z, InjOn F U := by
  have h : HasStrictDerivAt F (deriv F z) z :=
    hF.hasStrictFDerivAt.hasStrictDerivAt
  have e := (h.hasStrictFDerivAt_equiv hz).eventually_left_inverse
  refine ⟨_,e,?_⟩
  intro x hx y hy he
  exact Eq.trans (Eq.symm (show HasStrictDerivAt.localInverse F _ z h hz (F x) = x from hx))
    ((congrArg _ he).trans hy)

/-- A compact set with regular, distinct preimages has a single
holomorphic inverse in a neighborhood of its image. -/
theorem regular_neighborhood (hF : AnalyticOnNhd ℂ F (ball 0 1))
    {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ ball (0:ℂ) 1)
    (hj : InjOn F K) (hr : ∀ z ∈ K, deriv F z ≠ 0) :
    ∃ (U : Set ℂ) (φ : ℂ → ℂ), IsOpen U ∧ F '' K ⊆ U ∧
      DifferentiableOn ℂ φ U ∧ MapsTo φ U (ball 0 1) ∧
      (∀ w ∈ U, F (φ w) = w) ∧ (∀ z ∈ K, φ (F z) = z) := by
  obtain ⟨V,hV,hKV,hjV⟩ := hj.exists_isOpen_superset hc
    (fun z hz => (hF _ (hk hz)).continuousAt)
    (fun z hz => regular_inj (hF _ (hk hz)) (hr z hz))
  let W := V ∩ (ball (0:ℂ) 1 ∩ deriv F ⁻¹' ({0}ᶜ : Set ℂ))
  have hW : IsOpen W := hV.inter
    (hF.deriv.continuousOn.isOpen_inter_preimage isOpen_ball isClosed_singleton.isOpen_compl)
  have hKW : K ⊆ W := fun z hz => ⟨hKV hz,hk hz,hr z hz⟩
  have hjW : InjOn F W := hjV.mono inter_subset_left
  have hdr (z : ℂ) (hz : z ∈ W) : HasStrictDerivAt F (deriv F z) z :=
    (hF z hz.2.1).hasStrictFDerivAt.hasStrictDerivAt
  have hn (z : ℂ) (hz : z ∈ W) : deriv F z ≠ 0 := hz.2.2
  have hopen : IsOpen (F '' W) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [← (hdr z hz).map_nhds_eq (hn z hz)]
    exact image_mem_map (hW.mem_nhds hz)
  let φ := Function.invFunOn F W
  have hleft (z : ℂ) (hz : z ∈ W) : φ (F z) = z := hjW.leftInvOn_invFunOn hz
  refine ⟨F '' W,φ,hopen,image_mono hKW,?_,?_,?_,fun z hz => hleft z (hKW hz)⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hl : ∀ᶠ x in 𝓝 z, φ (F x) = x :=
      (hW.eventually_mem hz).mono (fun _ hx => hleft _ hx)
    exact ((hdr z hz).to_local_left_inverse (hn z hz) hl).hasDerivAt.differentiableAt.differentiableWithinAt
  · rintro _ ⟨z,hz,rfl⟩
    rw [hleft _ hz]
    exact hz.2.1
  · rintro _ ⟨z,hz,rfl⟩
    rw [hleft _ hz]

theorem DiskBranch.critical_boundary (hp : DiskBranch F ψ R)
    (hF : AnalyticOnNhd ℂ F (ball 0 1))
    (hmax : ∀ S φ, DiskBranch F φ S → S ≤ R)
    {φ : ℂ → ℂ} (hcont : ContinuousOn φ (closedBall 0 R))
    (heq : EqOn φ ψ (ball 0 R)) (hm : MapsTo φ (closedBall 0 R) (ball 0 1))
    (he : ∀ w ∈ closedBall (0:ℂ) R, F (φ w) = w) :
    ∃ w ∈ sphere (0:ℂ) R, deriv F (φ w) = 0 := by
  by_contra! hbad
  let K := φ '' closedBall (0:ℂ) R
  have hc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hcont
  have hk : K ⊆ ball (0:ℂ) 1 := image_subset_iff.mpr hm
  have hj : InjOn F K := by
    rintro _ ⟨w,hw,rfl⟩ _ ⟨v,hv,rfl⟩ h
    rw [he w hw,he v hv] at h
    rw [h]
  have hr : ∀ z ∈ K, deriv F z ≠ 0 := by
    rintro _ ⟨w,hw,rfl⟩
    rcases (mem_closedBall.mp hw).lt_or_eq with h|h
    · have hb := mem_ball.mpr h
      rw [heq hb]
      exact hp.regular_interior hF hb
    · exact hbad w (mem_sphere.mpr h)
  obtain ⟨U,f,hU,hs,hd,hb,hf,_⟩ := regular_neighborhood hF hc hk hj hr
  have hsub : closedBall (0:ℂ) R ⊆ U := by
    intro w hw
    exact hs ⟨φ w,mem_image_of_mem _ hw,he w hw⟩
  obtain ⟨δ,hδ,hwide⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open hU hsub
  rw [thickening_closedBall hδ hp.1.le] at hwide
  exact not_le_of_gt (lt_add_of_pos_left R hδ)
    (hmax _ f ⟨add_pos hδ hp.1,hd.mono hwide,hb.mono_left hwide,fun w hw => hf w (hwide hw)⟩)

/-- An oscillatory phase and a maximal inverse branch yield a continuous
extension with a critical preimage on the boundary circle. -/
theorem DiskBranch.selected_boundary {g : ℂ → ℂ} {q : ℕ}
    (hp : DiskBranch (inverseMap g q) ψ R) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hq : 0 < q) (hmax : ∀ S φ, DiskBranch (inverseMap g q) φ S → S ≤ R)
    (hn : NoFlatPath g) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 R) ∧ EqOn φ ψ (ball 0 R) ∧
      MapsTo φ (closedBall 0 R) (ball 0 1) ∧
      (∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w) ∧
      ∃ w ∈ sphere (0:ℂ) R, deriv (inverseMap g q) (φ w) = 0 := by
  have hF := inverseMap_analytic hg q
  obtain ⟨r,hr,hc⟩ := inverse_nonescape_of_holomorphic hq hp.1 hg.continuousOn
    hp.2.1 hp.2.2.1 hp.2.2.2 hn
  obtain ⟨φ,hcont,heq,hbound⟩ := hp.closed_extension hF hr.2 hc
  have hm : MapsTo φ (closedBall 0 R) (ball 0 1) :=
    fun w hw => mem_ball_zero_iff.mpr ((hbound w hw).1.trans_lt hr.2)
  have he := fun w hw => (hbound w hw).2
  exact ⟨φ,hcont,heq,hm,he,hp.critical_boundary hF hmax hcont heq hm he⟩

end Hopkins
