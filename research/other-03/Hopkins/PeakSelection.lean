import Hopkins.PairPersistence
import Hopkins.Nonresonance
import Hopkins.PaperLimit

/-!
# Fixed offsets from unperturbed winding contours

For the actual model, nonresonance and perturbation are conclusions.
At this stage the only contour input is an unperturbed upper peak for
every sufficiently large integer ratio.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory Set Metric
open scoped ComplexConjugate

def InteriorPeaks [Palette] : Prop :=
  ∀ᵐ ω ∂model, ∀ᶠ q : ℕ in atTop, ∃ u : ℝ, PeakPair (limitPhase (exponentialX ω) 1) q u

theorem limitPhase_real (x : ℕ → ℝ) (γ : ℝ) (z : ℂ) :
    limitPhase x γ (conj z) = conj (limitPhase x γ z) := phaseSeries_conj _ z

theorem limitPhase_origin (x : ℕ → ℝ) (γ : ℝ) : limitPhase x γ 0 = 0 := by
  unfold limitPhase phaseSeries
  rw [← tsum_zero (β := ℕ) (α := ℂ)]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · simp [hk,limitCoeff]
  · simp [zero_pow hk]

theorem perturb_single {x : ℕ → ℝ} {q u : ℝ}
    (ha : ∀ γ : ℝ, AnalyticOnNhd ℂ (limitPhase x γ) (ball 0 1))
    (hl : TendstoLocallyUniformlyOn (fun j : ℕ => limitPhase x (1 - 1 / (j:ℝ)))
      (limitPhase x 1) atTop (ball 0 1))
    (hq : 0 < q) (hp : PeakPair (limitPhase x 1) q u)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop (𝓝 q)) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 u) ∧ ∀ᶠ j : ℕ in atTop,
      PeakPair (limitPhase x (1 - 1/(j:ℝ))) (Q j) (v j) := by
  obtain ⟨z,hz⟩ := hp.witness
  obtain ⟨w,hw,he⟩ := hz.persist hq (ha 1) (Eventually.of_forall fun j => ha _)
    hl (Eventually.of_forall fun _ z _ => limitPhase_real _ _ z) hQ
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr fun he => by
    have hh := hz.data.2.1
    simp [he] at hh
  refine ⟨fun i => (w i).re / ‖w i‖,?_,?_⟩
  · rw [hz.data.2.2.1]
    exact (Complex.continuous_re.continuousAt.tendsto.comp hw).div hw.norm hn
  filter_upwards [he] with i hi
  obtain ⟨c,hc,hd,hs,t,ht,he',hpos,hu,hp,hp',hh,hg⟩ := hi
  rw [← he'] at hpos hu hh hg
  exact ⟨(ha _).differentiableOn,fun z _ => limitPhase_real _ _ z,c,hc,hd,hs,t,ht,
    hpos,he' ▸ hu,hp,hp',hh,hg⟩

theorem select_interior [Palette] (hpeak : InteriorPeaks) (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2,
      b < model.real {ω | ∃ u v, PairAt (exponentialX ω) q j u v ∧
        chebU u (L-1) * chebCube v (L-3) < 0} := by
  let P := fun q j ω => PairAt (exponentialX ω) q j
  have h : ∀ᵐ ω ∂model, ∀ᶠ q in atTop, ∃ z : ℂ, Nonresonant z ∧ ∃ u v : ℕ → ℝ,
     Tendsto u atTop (𝓝 z.re) ∧ Tendsto v atTop (𝓝 z.re) ∧
     ∀ᶠ j in atTop, P q j ω (u j) (v j) := by
    filter_upwards [hpeak,model_ae_nonresonant,model_ae_phase_analytic,model_ae_phase_perturb]
      with ω hp hn ha hl
    filter_upwards [hp,eventually_gt_atTop 0] with q hq hpos
    obtain ⟨a,hh⟩ := hq
    obtain ⟨z,hz⟩ := hh.witness
    obtain ⟨hd,hi,hu,he⟩ := hz.data
    rw [Complex.ofReal_natCast] at he
    have hnr := hn q hpos z (mem_ball_zero_iff.mpr hd) he hi.ne'
    have hq' := Nat.cast_pos (α := ℝ) |>.mpr hpos
    have hq₁ : Tendsto (fun j : ℕ => (q:ℝ) + 1/(j:ℝ)) atTop (𝓝 (q:ℝ)) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add (q:ℝ)
    obtain ⟨u,tu,h₁⟩ := perturb_single ha hl hq' hh hq₁
    obtain ⟨v,tv,h₂⟩ := perturb_single ha hl hq' hh tendsto_const_nhds
    refine ⟨_,normalized_phase z hnr,u,v,?_,?_,h₁.and h₂⟩
    · rwa [Complex.div_ofReal_re,← hu]
    · rwa [Complex.div_ofReal_re,← hu]
  let S (q : ℕ) : Set (ℕ → ℝ) :=
    {ω | ∃ z : ℂ, Nonresonant z ∧ ∃ u v : ℕ → ℝ,
     Tendsto u atTop (𝓝 z.re) ∧ Tendsto v atTop (𝓝 z.re) ∧
     ∀ᶠ j in atTop, P q j ω (u j) (v j)}
  have h₀ : b < model.real Set.univ := by rwa [measureReal_univ_eq_one]
  have hS : ∀ᶠ q in atTop, b < model.real (S q) :=
    eventual_lower h₀ (h.mono (fun _ hw _ => hw))
  obtain ⟨q,hq,hqs⟩ := ((eventually_ge_atTop 1).and hS).exists
  let E (L : ℕ) := {ω | ∀ᶠ j in atTop, ω ∈ Hit P q L j}
  have hgood : ∀ᵐ ω ∂model, ω ∈ S q → ∃ z : ℂ, Nonresonant z ∧ ∀ L, Good z L → ω ∈ E L := by
    apply Filter.Eventually.of_forall
    rintro ω ⟨z,hz,u,v,hu,hv,hp⟩
    refine ⟨z,hz,?_⟩
    intro L hg
    exact (hp.and (negative_persists hg hu hv)).mono
      (fun j hj => ⟨u j,v j,hj.1,hj.2⟩)
  obtain ⟨L,hL,hLE⟩ := common_offset_outer hqs hgood 3
  have hj : ∀ᶠ j in atTop, b < model.real (Hit P q L j) :=
    eventual_lower hLE (Filter.Eventually.of_forall fun _ hω => hω)
  exact ⟨q,hq,L,hL,((eventually_ge_atTop 2).and hj).exists⟩

end Hopkins
