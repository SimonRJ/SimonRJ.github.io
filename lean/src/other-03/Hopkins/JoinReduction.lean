import Hopkins.ArcPeaks
import Hopkins.FromBoundary
import Hopkins.LinkTools
import Hopkins.DoubleArc
import Hopkins.UpperPair

/-!
# Choosing one common pair of endpoints

First choose the angular width on the original circle. Then choose
the outer radius close enough to that circle. The chart conditions
must hold for both endpoints at this same choice of radius.
-/
namespace Hopkins
open Metric Set Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {g ψ φ χ X U : ℂ → ℂ} {q : ℕ} {v : ℂ} {R D δ ε : ℝ}

private theorem angle_limit (hcont : ContinuousOn φ (closedBall 0 R))
    (hv : v ∈ sphere (0:ℂ) R) :
    Tendsto (fun θ => (φ (windowArg v (-θ)),φ (windowArg v θ))) (𝓝[>] (0:ℝ)) (𝓝 (φ v,φ v)) := by
  have hm : Tendsto (windowArg v) (𝓝 (0:ℝ)) (𝓝[closedBall 0 R] v) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (windowArg v) := by unfold windowArg; fun_prop
    refine ⟨by simpa [windowArg] using hc.tendsto 0, Eventually.of_forall fun θ => ?_⟩
    rw [mem_closedBall_zero_iff,windowArg_norm]
    exact mem_closedBall_zero_iff.mp (sphere_subset_closedBall hv)
  have ht := (hcont _ (sphere_subset_closedBall hv)).tendsto.comp hm
  have ht' : Tendsto (fun θ => -θ) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0:ℝ)
  exact ((ht.comp ht').prodMk_nhds ht).mono_left nhdsWithin_le_nhds

private theorem radius_limit (hc : RegularCollar g q R δ v φ χ ε)
    (hR : 0 < R) {u : ℂ} (hu : u ∈ regularCore R δ v) :
    Tendsto (fun S => outerLift R S χ u) (𝓝[>] R) (𝓝 (φ u)) := by
  have hl := (hc.analytic u (self_subset_thickening hc.positive _ hu)).continuousAt.tendsto
  rw [hc.agrees hu] at hl
  have h : Continuous (fun S : ℝ => ((S/R:ℝ):ℂ)*u) := by fun_prop
  have ht : Tendsto (fun S => ((S/R:ℝ):ℂ)*u) (𝓝[>] R) (𝓝 u) := by
    simpa only [div_self hR.ne',Complex.ofReal_one,one_mul] using
      (h.continuousWithinAt (x := R) (s := Ioi R)).tendsto
  exact hl.comp ht

theorem join_selected_arcs (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hs : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z)) (hq : 0 < q)
    (hp : DiskBranch (inverseMap g q) ψ R) (hcont : ContinuousOn φ (closedBall 0 R))
    (heq : EqOn φ ψ (ball 0 R)) (hm : MapsTo φ (closedBall 0 R) (ball 0 1))
    (he : ∀ w ∈ closedBall (0:ℂ) R, inverseMap g q (φ w) = w)
    (hv : v ∈ sphere (0:ℂ) R) (hpv : SelectedPair g q R φ v)
    (hchart : SaddleData g q (φ v) X U D) (hu : 0 < v.im)
    (houter : ∀ᶠ θ in 𝓝[>] (0:ℝ), ∀ δ ε χ, RegularCollar g q R δ v φ χ ε →
      windowArg v (-θ) ∈ regularCore R δ v → windowArg v θ ∈ regularCore R δ v →
      ∀ᶠ S in 𝓝[>] R, OuterEnds g q R (outerLift R S χ (windowArg v (-θ))) (outerLift R S χ (windowArg v θ)))
    (hinner : ∀ᶠ p : ℂ × ℂ in 𝓝 (φ v,φ v), cost g q p.1 < -(q:ℝ)*Real.log R →
      cost g q p.2 < -(q:ℝ)*Real.log R → (X p.1).im * (X p.2).im < 0 →
      PeakLink (ArcSafe g q R) p.1 p.2 U) :
    PeakWitness g q ((φ v).re / ‖φ v‖) (φ v) := by
  have hw := window_orientation hg hs hq hp hcont heq hm he hv hpv hchart
  have hclose := (angle_limit hcont hv).eventually (eventually_eventually_nhds.mpr hinner)
  obtain ⟨θ,⟨δ,_,ε,χ,hc,hminus,hplus,hl⟩,ho,hi⟩ := (hw.and (houter.and hclose)).exists
  have hlim := (radius_limit hc hp.1 hminus).prodMk_nhds (radius_limit hc hp.1 hplus)
  obtain ⟨S,⟨h₁,h₂,hsign⟩,⟨x,y,hx,hy,hx',hy',ha,hb⟩,hi'⟩ :=
    (hl.and ((ho δ ε χ hc hminus hplus).and (hlim.eventually hi))).exists
  have hlink := hi' h₁.2.2.2.2 h₂.2.2.2.2 hsign
  have hfull := PeakLink.extend hlink ha hb
  have hn : ‖φ v‖ ∈ Ioo (0:ℝ) 1 := by
    refine ⟨norm_pos_iff.mpr ?_,mem_ball_zero_iff.mp (hm (sphere_subset_closedBall hv))⟩
    intro h
    have hh := hpv.positive
    rw [h,Complex.zero_im] at hh
    exact lt_irrefl _ hh
  have hpos : 0 < (inverseMap g q (φ v)).im := by rwa [he v (sphere_subset_closedBall hv)]
  obtain ⟨c,hturn,hdiff,hsym,hgap,k,hk,hk'⟩ :=
    double_arc hfull hx hy hx' hy' hg hs hchart.origin hn hpos
  exact witness_from_double_arc hg hs hq hchart hpv.positive (lifted_cost hp.1 hq he hv)
    hturn hdiff hsym hgap hk hk'

end
end Hopkins
