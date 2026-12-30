import Hopkins.TCUniformGap

/-!
# Uniform bounds for the moving winding contours

The affine motion converges to the identity in the closed-interval
C¹ topology. Consequently all nodes stay in one compact annulus in
the disk and the logarithmic contour Jacobian stays bounded.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set Metric
open scoped ComplexConjugate

variable {g : ℂ → ℂ} {q u : ℝ} {z : ℂ} {w : ℕ → ℂ}

theorem PeakWitness.movingJac_limit (h : PeakWitness g q u z) (hw : Tendsto w atTop (𝓝 z))
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun p : ℕ × ℝ => logJac (h.movingCurve (w p.1)) p.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s) (𝓝 (logJac h.curve s)) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[Icc (0:ℝ) 1] s
  have hc := h.curve_spec.1
  have hd := h.curve_spec.2.1
  have hz := h.data.2.1
  have hn : Tendsto (fun p : ℕ × ℝ => h.movingCurve (w p.1) p.2) l (𝓝 (h.curve s)) :=
    tendsto_movePoint hz (hw.comp tendsto_fst) ((hc.cont s hs).tendsto.comp tendsto_snd)
  have hsc : Tendsto (fun p : ℕ × ℝ => (((w p.1).im / z.im : ℝ):ℂ)) l (𝓝 1) := by
    have h' : Tendsto (fun p : ℕ × ℝ => (w p.1).im) l (𝓝 z.im) :=
      (Complex.continuous_im.tendsto _).comp (hw.comp tendsto_fst)
    simpa only [div_self hz.ne',Complex.ofReal_one] using (h'.div_const z.im).ofReal
  have hd' := hd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hder : Tendsto (fun p : ℕ × ℝ => derivWithin (h.movingCurve (w p.1)) (Icc 0 1) p.2)
      l (𝓝 (derivWithin h.curve (Icc 0 1) s)) := by
    have h' := hsc.mul ((hd' s hs).tendsto.comp tendsto_snd)
    rw [one_mul] at h'
    apply h'.congr'
    have hint : ∀ᶠ p : ℕ × ℝ in l, p.2 ∈ Icc (0:ℝ) 1 :=
      tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [hint] with p hp
    symm
    exact (((hd.differentiableOn le_rfl _ hp).hasDerivWithinAt.const_mul
      (((w p.1).im / z.im : ℝ):ℂ)).add_const
        (((w p.1).re - (w p.1).im/z.im*z.re : ℝ):ℂ)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ hp)
  exact (hder.div hn (hc.ne_zero hs)).div_const twoPiI

theorem PeakWitness.movingCurve_bounds (h : PeakWitness g q u z) (hw : Tendsto w atTop (𝓝 z)) :
    ∃ a R D : ℝ, 0 < a ∧ a < 1 ∧ 0 < R ∧ 0 < D ∧
      ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      ‖h.movingCurve (w i) s‖ ≤ a ∧ ‖(h.movingCurve (w i) s)⁻¹‖ ≤ R ∧
      ‖logJac (h.movingCurve (w i)) s‖ ≤ D := by
  have hc := h.curve_spec.1
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.cont.norm
  obtain ⟨a,ha,ha'⟩ := exists_between (hc.disk t ht).2
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.cont.inv₀ (fun _ hs => hc.ne_zero hs))
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.jac_cont h.curve_spec.2.1)
  have hR₀ := (norm_nonneg _).trans (hR _ ht)
  have hD₀ := (norm_nonneg _).trans (hD _ ht)
  refine ⟨a,R+1,D+1,(hc.disk t ht).1.trans ha,ha',by positivity,by positivity,?_⟩
  suffices h' : ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1, s ∈ Icc (0:ℝ) 1 →
      ‖h.movingCurve (w i) s‖ ≤ a ∧ ‖(h.movingCurve (w i) s)⁻¹‖ ≤ R+1 ∧
      ‖logJac (h.movingCurve (w i)) s‖ ≤ D+1 from h'.mono (fun _ hi s hs => hi s hs hs)
  apply eventually_forall_compact isCompact_Icc
  intro s hs
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[Icc (0:ℝ) 1] s
  have hn : Tendsto (fun p : ℕ × ℝ => h.movingCurve (w p.1) p.2) l (𝓝 (h.curve s)) :=
    tendsto_movePoint h.data.2.1 (hw.comp tendsto_fst) ((hc.cont s hs).tendsto.comp tendsto_snd)
  have ha₁ := hn.norm.eventually_lt_const (lt_of_le_of_lt (ht' hs) ha)
  have hR₁ := (hn.inv₀ (hc.ne_zero hs)).norm.eventually_lt_const
    (lt_add_of_le_of_pos (hR _ hs) zero_lt_one)
  have hD₁ := (h.movingJac_limit hw hs).norm.eventually_lt_const
    (lt_add_of_le_of_pos (hD _ hs) zero_lt_one)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (ha₁.and (hR₁.and hD₁))
  filter_upwards [hP.prod_mk (eventually_nhdsWithin_iff.mp hQ)] with p hp hmem
  have hall := hPQ hp.1 (hp.2 hmem)
  exact ⟨hall.1.le,hall.2.1.le,hall.2.2.le⟩

end Hopkins
