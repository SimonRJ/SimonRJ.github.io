import Hopkins.TCSaddleTerm

/-! # Local complex Gaussian limits at both conjugate saddles -/
noncomputable section
namespace Hopkins
open Filter Metric Topology Set
open scoped ComplexConjugate

def tcLocalFactor (c : ℝ → ℂ) (t : ℝ) (a z ξ : ℂ) (r : ℝ) (k : ℕ)
    (G : ℂ → ℂ) (x : ℝ) : ℂ :=
  logJac (movePoint a z ∘ c) (localParameter c t (Real.sqrt r) x) /
    (‖rawTangent c t‖:ℂ) *
  tcRatio k G r ξ (localNode c t a z (Real.sqrt r) x)

def tcDensity (β α : ℂ) (x : ℝ) := α / (2*Real.pi) * tcGaussian β α x

theorem tcDensity_conj (β α : ℂ) (x : ℝ) :
    tcDensity (conj β) (conj α) x = conj (tcDensity β α x) := by
  simp only [tcDensity,tcGaussian_conj,map_mul,map_div₀,map_ofNat,Complex.conj_ofReal]

variable {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q u t : ℝ}
    {k r : ℕ → ℕ} {a : ℂ} {z : ℕ → ℂ}

theorem PeakWitness.tc_local_pair (h : PeakWitness g q u a)
    (ht : t ∈ Ioo (0:ℝ) 1) (ha : h.curve t = a)
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (ball 0 1))
    (hs : ∀ y ∈ ball (0:ℂ) 1, g (conj y) = conj (g y))
    (hS : ∀ᶠ i in atTop, ∀ y ∈ ball (0:ℂ) 1, G i (conj y) = conj (G i y))
    (hr : Tendsto r atTop atTop) (hQ : Tendsto (fun i => (k i:ℝ)/r i) atTop (𝓝 q))
    (hz : Tendsto z atTop (𝓝 a))
    (he : ∀ᶠ i in atTop, z i * deriv (G i) (z i) = ((k i:ℝ)/r i:ℝ)) (x : ℝ) :
    Tendsto (fun i => tcLocalFactor h.curve t a (z i) (z i) (r i) (k i) (G i) x)
      atTop (𝓝 (tcDensity (saddleBeta g q a) (unitTangent h.curve t) x)) ∧
    Tendsto (fun i => tcLocalFactor h.curve (1-t) a (z i) (conj (z i)) (r i) (k i) (G i) x)
      atTop (𝓝 (conj (tcDensity (saddleBeta g q a) (unitTangent h.curve t) x))) := by
  have hr' : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hsr := OPAC038.Limit.grow_sqrt.comp hr
  have hu := h.data.2.1
  have hb := h.data.1
  have hconj := h.curve_spec.2.2.1
  have ha' := (hconj t (Ioo_subset_Icc_self ht)).trans (congrArg _ ha)
  have ht' : 1-t ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
  have hn := h.curve_spec.1.ne_zero (Ioo_subset_Icc_self ht)
  have hn' := h.curve_spec.1.ne_zero (Ioo_subset_Icc_self ht')
  obtain ⟨hp,hp'⟩ := h.peaks_of_value ht ha
  obtain ⟨hw,hw'⟩ := h.local_limits ht ha hz hsr x
  constructor
  · have hd := localNode_scaled hu hz hsr (hp.1.differentiableAt (by decide)) hn x
    simp only [ha,movePoint_self hu] at hd
    exact (localNode_jacobian hu hz hsr hp.1 hn ht x).mul
      (tc_ratio_limit hu.ne' hb hg hG hl hr' hQ hz hw he x hd)
  · have hd := localNode_scaled hu hz hsr (hp'.1.differentiableAt (by decide)) hn' x
    simp only [ha',movePoint_conj,movePoint_self hu] at hd
    have hze : ∀ᶠ i in atTop, conj (z i) * deriv (G i) (conj (z i)) =
        ((k i:ℝ)/r i:ℝ) := by
      filter_upwards [he,hG,hS,hz.norm.eventually_lt_const hb] with i hei hgi hsi hbi
      rw [deriv_conj hgi hsi hbi,← map_mul,hei,Complex.conj_ofReal]
    have hz' := (continuous_star.tendsto a).comp hz
    have h₁ : (conj a).im ≠ 0 := by rw [Complex.conj_im]; exact neg_ne_zero.mpr hu.ne'
    have h₂ : ‖conj a‖ < 1 := by rwa [Complex.norm_conj]
    rw [← tcDensity_conj,← unit_tangent_conj hconj ht hp hp',
      ← saddle_beta_conj hg.differentiableOn hs (mem_ball_zero_iff.mpr hb)]
    exact (localNode_jacobian hu hz hsr hp'.1 hn' ht' x).mul
      (tc_ratio_limit h₁ h₂ hg hG hl hr' hQ hz' hw' hze x hd)

end Hopkins
