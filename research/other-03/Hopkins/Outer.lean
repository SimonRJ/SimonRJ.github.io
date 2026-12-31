import Hopkins.Tests

/-!
# Selection with outer probability

Only measurable supersets of the eventual-offset events are needed in the
finite-block estimate. They preserve outer probability. This removes any
need to prove measurability of the parameter-dependent saddle relation.
-/
namespace Hopkins
open MeasureTheory Filter Topology Complex

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem common_offset_outer {S : Set Ω} {E : ℕ → Set Ω} {b : ℝ}
    (hl : b < μ.real S)
    (h : ∀ᵐ ω ∂μ, ω ∈ S → ∃ z : ℂ, Nonresonant z ∧ ∀ L, Good z L → ω ∈ E L)
    (K : ℕ) : ∃ L ≥ K, b < μ.real (E L) := by
  let F (i : ℕ) := toMeasurable μ (E i)
  have hf : ∀ᵐ ω ∂μ, ω ∈ S → ∃ z : ℂ, Nonresonant z ∧ ∀ L, Good z L → ω ∈ F L := by
    filter_upwards [h] with ω hω
    intro hs
    obtain ⟨z,hz,hg⟩ := hω hs
    exact ⟨z,hz,fun L hL => subset_toMeasurable μ _ (hg L hL)⟩
  obtain ⟨L,hL,hh⟩ := common_offset (fun i => measurableSet_toMeasurable μ (E i)) hl hf K
  exact ⟨L,hL,by simpa only [Measure.real, measure_toMeasurable] using hh⟩

/-- Fixed parameters for a strict lower bound on the outer measure. -/
theorem select_outer {P : ℕ → ℕ → Ω → ℝ → ℝ → Prop}
    (hc : ∀ᵐ ω ∂μ, CriticalData P ω)
    (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, b < μ.real (Hit P q L j) := by
  have h : ∀ᵐ ω ∂μ, ∀ᶠ q in atTop, ∃ z : ℂ, Nonresonant z ∧ ∃ u v : ℕ → ℝ,
     Tendsto u atTop (𝓝 z.re) ∧ Tendsto v atTop (𝓝 z.re) ∧
     ∀ᶠ j in atTop, P q j ω (u j) (v j) := by
    filter_upwards [hc] with ω hω
    obtain ⟨h,D,z,w,C,hcont,hw,hgap,hdisk,hcrit,hder,hray,hpair⟩ := hω
    have hnr := eventual_nonreal_of_critical hcont hw hgap hdisk hcrit hder hray
    filter_upwards [hnr,hpair] with q hq hp
    obtain ⟨hk,u,v,hu,hv,hp'⟩ := hp hq
    refine ⟨_, normalized_phase (z q) hk, u, v, ?_, ?_, hp'⟩
    · rwa [div_ofReal_re]
    · rwa [div_ofReal_re]
  let S (q : ℕ) : Set Ω :=
    {ω | ∃ z : ℂ, Nonresonant z ∧ ∃ u v : ℕ → ℝ,
     Tendsto u atTop (𝓝 z.re) ∧ Tendsto v atTop (𝓝 z.re) ∧
     ∀ᶠ j in atTop, P q j ω (u j) (v j)}
  have h₀ : b < μ.real Set.univ := by rwa [measureReal_univ_eq_one]
  have hS : ∀ᶠ q in atTop, b < μ.real (S q) :=
    eventual_lower h₀ (h.mono (fun _ hw _ => hw))
  obtain ⟨q,hq,hqs⟩ := ((eventually_ge_atTop 1).and hS).exists
  let E (L : ℕ) := {ω | ∀ᶠ j in atTop, ω ∈ Hit P q L j}
  have hgood : ∀ᵐ ω ∂μ, ω ∈ S q → ∃ z : ℂ, Nonresonant z ∧ ∀ L, Good z L → ω ∈ E L := by
    apply Filter.Eventually.of_forall
    rintro ω ⟨z,hz,u,v,hu,hv,hp⟩
    refine ⟨z,hz,?_⟩
    intro L hg
    exact (hp.and (negative_persists hg hu hv)).mono
      (fun j hj => ⟨u j,v j,hj.1,hj.2⟩)
  obtain ⟨L,hL,hLE⟩ := common_offset_outer hqs hgood 3
  have hj : ∀ᶠ j in atTop, b < μ.real (Hit P q L j) :=
    eventual_lower hLE (Filter.Eventually.of_forall fun _ hω => hω)
  exact ⟨q,hq,L,hL,((eventually_ge_atTop 2).and hj).exists⟩

end Hopkins
