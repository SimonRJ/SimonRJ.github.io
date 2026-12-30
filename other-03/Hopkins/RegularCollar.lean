import Hopkins.SelectedData

/-!
# A symmetric regular inverse on the collar away from two windows

Remove equal open neighborhoods of the only two critical arguments.
A compact remainder admits one analytic inverse on a full open collar,
agreeing with the chosen branch on the remainder. Reflection symmetry
persists after shrinking the collar by compactness. On the lifted outer
circle the exact phase height has a strict gap.
-/
namespace Hopkins
open Set Metric Filter Topology
open scoped ComplexConjugate

def regularCore (R δ : ℝ) (v : ℂ) : Set ℂ :=
  closedBall (0:ℂ) R ∩ {y | δ ≤ dist y v} ∩ {y | δ ≤ dist y (conj v)}

theorem regularCore_compact (R δ : ℝ) (v : ℂ) : IsCompact (regularCore R δ v) :=
  ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
    (continuous_id.dist continuous_const))).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))

theorem regularCore_conj {R δ : ℝ} {v y : ℂ} (h : y ∈ regularCore R δ v) :
    conj y ∈ regularCore R δ v := by
  have h₁ := h.1.1
  have h₂ := h.2
  have h₃ := h.1.2
  constructor
  · constructor
    · simpa only [mem_closedBall,dist_zero_right,Complex.norm_conj] using h₁
    · change δ ≤ dist y (conj v) at h₂
      change δ ≤ dist (conj y) v
      simpa only [starRingEnd_self_apply] using h₂.trans_eq (Complex.dist_conj_conj y (conj v)).symm
  · change δ ≤ dist (conj y) (conj v)
    rwa [Complex.dist_conj_conj]

variable {g ψ φ χ : ℂ → ℂ} {R δ ε : ℝ} {q : ℕ} {v : ℂ}

/-- Data on a thickening of the closed disk with two open windows
removed. The collar thickness may depend on both the phase and δ. -/
structure RegularCollar (g : ℂ → ℂ) (q : ℕ) (R δ : ℝ) (v : ℂ)
    (φ χ : ℂ → ℂ) (ε : ℝ) : Prop where
  positive : 0 < ε
  analytic : AnalyticOnNhd ℂ χ (thickening ε (regularCore R δ v))
  agrees : EqOn χ φ (regularCore R δ v)
  disk : MapsTo χ (thickening ε (regularCore R δ v)) (ball 0 1)
  inverse : ∀ y ∈ thickening ε (regularCore R δ v), inverseMap g q (χ y) = y
  symm : ∀ y ∈ thickening ε (regularCore R δ v), χ (conj y) = conj (χ y)

private theorem inverse_symm_near {y : ℂ} (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    {U : Set ℂ} (hu : IsOpen U) (hχ : ContinuousOn χ U)
    (hm : MapsTo χ U (ball 0 1)) (he : ∀ x ∈ U, inverseMap g q (χ x) = x)
    (hy : y ∈ U) (hy' : conj y ∈ U) (hconj : χ (conj y) = conj (χ y))
    (hd : deriv (inverseMap g q) (χ (conj y)) ≠ 0) :
    ∀ᶠ u in 𝓝 y, χ (conj u) = conj (χ u) := by
  have ha := (inverseMap_analytic hg q _ (hm hy')).hasStrictFDerivAt.hasStrictDerivAt
  have hstrict : HasStrictDerivAt (inverseMap g q) (deriv (inverseMap g q) (χ (conj y)))
      (χ (conj y)) := ha
  have hl := (hstrict.hasStrictFDerivAt_equiv hd).eventually_left_inverse
  have ht₁ : Tendsto (fun x => χ (conj x)) (𝓝 y) (𝓝 (χ (conj y))) :=
    (hχ.continuousAt (hu.mem_nhds hy')).tendsto.comp Complex.continuous_conj.continuousAt
  have ht₂ : Tendsto (fun x => conj (χ x)) (𝓝 y) (𝓝 (χ (conj y))) := by
    rw [hconj]
    exact Complex.continuous_conj.continuousAt.tendsto.comp
      (hχ.continuousAt (hu.mem_nhds hy)).tendsto
  filter_upwards [ht₁.eventually hl,ht₂.eventually hl,hu.eventually_mem hy,
    Complex.continuous_conj.continuousAt.preimage_mem_nhds (hu.mem_nhds hy')] with x hx hx' h₁ h₂
  change conj x ∈ U at h₂
  rw [he _ h₂] at hx
  rw [inverseMap_conj hs q (hm h₁),he _ h₁] at hx'
  exact hx.symm.trans hx'

theorem DiskBranch.regular_collar (hp : DiskBranch (inverseMap g q) ψ R)
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (hcont : ContinuousOn φ (closedBall 0 R))
    (heq : EqOn φ ψ (ball 0 R)) (hm : MapsTo φ (closedBall 0 R) (ball 0 1))
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    (hpv : SelectedPair g q R φ v) (hδ : 0 < δ) :
    ∃ ε χ, RegularCollar g q R δ v φ χ ε := by
  let F := inverseMap g q
  let S := regularCore R δ v
  have hF : AnalyticOnNhd ℂ F (ball 0 1) := inverseMap_analytic hg q
  have sub : S ⊆ closedBall 0 R := fun _ h => h.1.1
  have hc : IsCompact S := regularCore_compact R δ v
  have hinj : InjOn F (φ '' S) := by
    rintro _ ⟨w,hw,rfl⟩ _ ⟨u,hu,rfl⟩ he'
    have h := (he _ (sub hw)).symm.trans (he'.trans (he _ (sub hu)))
    rw [h]
  have hreg (w : ℂ) (hw : w ∈ S) : deriv F (φ w) ≠ 0 := by
    rcases (mem_closedBall.mp (sub hw)).lt_or_eq with h|h
    · rw [heq (mem_ball.mpr h)]
      exact hp.regular_interior hF (mem_ball.mpr h)
    · intro hd
      rcases (hpv.only w (mem_sphere.mpr h)).mp hd with h₁|h₂
      · have a : δ ≤ dist w v := hw.1.2
        rw [h₁,dist_self] at a
        exact not_le.mpr hδ a
      · have a : δ ≤ dist w (conj v) := hw.2
        rw [h₂,dist_self] at a
        exact not_le.mpr hδ a
  obtain ⟨U,χ,hu,hin,hχ,hχm,hχe,hleft⟩ := regular_neighborhood hF
    (hc.image_of_continuousOn (hcont.mono sub)) (hm.mono_left sub).image_subset
    hinj (by rintro _ ⟨w,hw,rfl⟩; exact hreg w hw)
  have hSU : S ⊆ U := fun w hw => hin ⟨φ w,mem_image_of_mem _ hw,he w (sub hw)⟩
  have hmatch : EqOn χ φ S := by
    intro w hw
    have h := hleft (φ w) (mem_image_of_mem _ hw)
    rwa [show F (φ w) = w from he w (sub hw)] at h
  let V := U ∩ {x : ℂ | χ (conj x) = conj (χ x)}
  have hSV : S ⊆ interior V := by
    intro w hw
    have hw' := regularCore_conj hw
    have hsymm : χ (conj w) = conj (χ w) := by
      rw [hmatch hw',hmatch hw,hpv.symm _ (sub hw)]
    have hder : deriv F (χ (conj w)) ≠ 0 := by
      rw [hmatch hw']
      exact hreg _ hw'
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (hu.mem_nhds (hSU hw))
      (inverse_symm_near hg hs hu hχ.continuousOn hχm hχe (hSU hw) (hSU hw') hsymm hder))
  obtain ⟨ε,hε,hw⟩ := hc.exists_thickening_subset_open isOpen_interior hSV
  have ht : thickening ε S ⊆ V := hw.trans interior_subset
  have hu' := ht.trans inter_subset_left
  exact ⟨ε,χ,⟨hε,(hχ.analyticOnNhd hu).mono hu',hmatch,hχm.mono_left hu',
    fun _ h => hχe _ (hu' h),fun _ h => (ht h).2⟩⟩

/-- A point lifted over any part of the collar exterior to the
critical circle has strictly lower height. -/
theorem RegularCollar.exterior_height (hc : RegularCollar g q R δ v φ χ ε)
    (hq : 0 < q) (hR : 0 < R) {y : ℂ}
    (hy : y ∈ thickening ε (regularCore R δ v)) (hout : R < ‖y‖) :
    cost g q (χ y) < -(q:ℝ) * Real.log R := by
  have hne : χ y ≠ 0 := by
    intro h
    have he := hc.inverse y hy
    rw [h,inverseMap_zero] at he
    exact (norm_pos_iff.mp (hR.trans hout)) he.symm
  rw [cost_inverseMap g hq hne,hc.inverse y hy]
  exact mul_lt_mul_of_neg_left (Real.log_lt_log hR hout)
    (neg_neg_of_pos (Nat.cast_pos.mpr hq))

/-- For a fixed enlarged radius the lift on every retained radial
direction stays in the same collar and has the same height. -/
theorem RegularCollar.radial_lift (hc : RegularCollar g q R δ v φ χ ε)
    (hq : 0 < q) (hR : 0 < R) {S : ℝ} (hS : S ∈ Ioo R (R+ε))
    {w : ℂ} (hw : w ∈ sphere (0:ℂ) R) (hm : w ∈ regularCore R δ v) :
    let y := ((S/R:ℝ):ℂ)*w
    y ∈ thickening ε (regularCore R δ v) ∧
    ‖χ y‖ < 1 ∧ χ y ≠ 0 ∧ inverseMap g q (χ y) = y ∧
    cost g q (χ y) = -(q:ℝ) * Real.log S ∧
    cost g q (χ y) < -(q:ℝ) * Real.log R := by
  let y := ((S/R:ℝ):ℂ)*w
  have hw' : ‖w‖ = R := by simpa only [mem_sphere,dist_zero_right] using hw
  have hy : ‖y‖ = S := by
    unfold y
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (div_nonneg (hR.trans hS.1).le hR.le),hw',div_mul_cancel₀ _ hR.ne']
  have hmem : y ∈ thickening ε (regularCore R δ v) := by
    apply mem_thickening_iff.mpr
    refine ⟨w,hm,?_⟩
    have h₁ := sub_nonneg.mpr ((one_le_div hR).mpr hS.1.le)
    rw [dist_eq_norm,show y-w = ((S/R-1:ℝ):ℂ)*w by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul],
      norm_mul,Complex.norm_real,Real.norm_of_nonneg h₁,hw',sub_mul,div_mul_cancel₀ _ hR.ne']
    linarith only [hS.2]
  have hne : χ y ≠ 0 := by
    intro h
    have he := hc.inverse y hmem
    rw [h,inverseMap_zero] at he
    exact (norm_pos_iff.mp (hy.symm ▸ hR.trans hS.1)) he.symm
  refine ⟨hmem,mem_ball_zero_iff.mp (hc.disk hmem),hne,hc.inverse _ hmem,?_,
    hc.exterior_height hq hR hmem (hS.1.trans_eq hy.symm)⟩
  change cost g q (χ y) = _
  rw [cost_inverseMap g hq hne,hc.inverse _ hmem,hy]

end Hopkins
