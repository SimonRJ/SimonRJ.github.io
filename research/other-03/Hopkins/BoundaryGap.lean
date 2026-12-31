import Hopkins.BoundarySeries
import Hopkins.EndpointGap
import Hopkins.EdgeLaw
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The real boundary endpoints are not maximizers

The edge fluctuation law yields a point of larger real part in the disk
for each endpoint separately. The maximum modulus principle applied to
the exponential supplies one point on the circle beating both.
-/
namespace Hopkins
open MeasureTheory Filter Set Metric Topology

theorem boundary_maximum [Palette] {ω : ℕ → ℝ} (hω : BoundedX ω) (hb : BlockControl ω) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (boundarySeries ω z).re ≤ (boundarySeries ω w).re := by
  have hd : DifferentiableOn ℂ (boundarySeries ω) (ball 0 1) :=
    hω.analytic.differentiableOn.congr (fun _ hz => boundary_inside hω hb (mem_ball_zero_iff.mp hz))
  have hc : ContinuousOn (boundarySeries ω) (closure (ball (0:ℂ) 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact boundary_continuous hb
  have hf : DiffContOnCl ℂ (fun z => Complex.exp (boundarySeries ω z)) (ball 0 1) :=
    ⟨hd.cexp,hc.cexp⟩
  obtain ⟨w,hw,hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨0,mem_ball_self zero_lt_one⟩ hf
  refine ⟨w,mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw),?_⟩
  rw [closure_ball _ one_ne_zero] at hmax
  intro z hz
  simpa only [Function.comp_apply,Complex.norm_exp,Real.exp_le_exp] using isMaxOn_iff.mp hmax z hz

theorem model_boundary_max_gap [Palette] :
    ∀ᵐ ω ∂model, ∃ w : ℂ, ‖w‖ = 1 ∧
      max (boundarySeries ω 1).re (boundarySeries ω (-1)).re < (boundarySeries ω w).re ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (boundarySeries ω z).re ≤ (boundarySeries ω w).re := by
  have hp : |(1:ℝ)| = 1 := abs_one
  have hm : |(-1:ℝ)| = 1 := by simp
  filter_upwards [ae_boundedX, model_block_control, edge_ae hp, edge_ae hm] with ω hω hb hp' hm'
  obtain ⟨w,hw,hmax⟩ := boundary_maximum hω hb
  have hstrict (η : ℝ) (hη : |η| = 1) (h : ω ∈ edgeEvent η) :
      (boundarySeries ω (η:ℂ)).re < (boundarySeries ω w).re := by
    obtain ⟨z,hz,hz'⟩ := endpoint_gap hω hb hη h
    rw [← boundary_inside hω hb hz] at hz'
    exact hz'.trans_le (hmax z (mem_closedBall_zero_iff.mpr hz.le))
  refine ⟨w,hw,max_lt ?_ ?_,hmax⟩
  · simpa only [Complex.ofReal_one] using hstrict _ hp hp'
  · simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hstrict _ hm hm'

theorem model_boundary_gap [Palette] :
    ∀ᵐ ω ∂model, ∃ w : ℂ, ‖w‖ = 1 ∧
      max (boundarySeries ω 1).re (boundarySeries ω (-1)).re < (boundarySeries ω w).re := by
  filter_upwards [model_boundary_max_gap] with ω h
  obtain ⟨w,hw,hgap,_⟩ := h
  exact ⟨w,hw,hgap⟩

end Hopkins
