import Hopkins.BoundaryGap
import Hopkins.SelectedData
import Hopkins.SaddleChart
import Hopkins.TieRoots
import Hopkins.PeakSelection

/-!
# From path oscillation to a selected pair and on to fixed parameters

The two inputs in this file are kept distinct. No assertion of either
the path oscillation estimate or the contour gluing theorem is made.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory Metric Set
open scoped ComplexConjugate

/-- OPEN. One successful scale per constant suffices. -/
def PathOscillation [Palette] : Prop :=
  ∀ᵐ ω ∂model, NoFlatPath (limitPhase (exponentialX ω) 1)

/-- OPEN. Join the two local descent arcs through the selected critical
points to the regular lifted arcs, preserving the strict exterior gap. -/
def JoinContours : Prop :=
  ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 1) → g 0 = 0 →
    (∀ u ∈ ball (0:ℂ) 1, g (conj u) = conj (g u)) →
    ∀ q : ℕ, 0 < q → ∀ z : ℂ, SelectedData g q z → SaddleChart g q z →
      PeakWitness g q (z.re / ‖z‖) z

/-- This implication is unconditional, including the exceptional-set
claims for the exponential series. Only its antecedent on each sample
is left to be established for almost every sample. -/
theorem model_selection_if_oscillating [Palette] :
    ∀ᵐ ω ∂model, NoFlatPath (limitPhase (exponentialX ω) 1) →
      ∀ᶠ q : ℕ in atTop, ∃ z : ℂ,
        SelectedData (limitPhase (exponentialX ω) 1) q z ∧
        SaddleChart (limitPhase (exponentialX ω) 1) q z ∧
        ∀ k : ℕ, 0 < k → (z^k).im ≠ 0 := by
  filter_upwards [model_ae_phase_analytic,model_ae_no_ties,model_ae_simple,
    model_ae_nonresonant,model_boundary_continuous,model_boundary_gap]
    with ω ha ht hs hr hc hg
  intro hn
  obtain ⟨w,hw,hgap⟩ := hg
  have hb := eventual_selected (H := fun z => (boundarySeries ω z).re)
    (ha 1) (limitPhase_origin _ _) (fun u _ => limitPhase_real _ _ u)
    ht hs (Complex.continuous_re.comp_continuousOn hc.1) (fun z hz => congrArg Complex.re (hc.2 _ hz))
    hw hgap hn
  filter_upwards [hb,eventually_gt_atTop 0] with q hq hp
  obtain ⟨z,hz⟩ := hq
  have hd := mem_ball_zero_iff.mpr hz.disk
  exact ⟨z,hz,saddle_chart (ha 1) hp hd hz.simple,hr q hp z hd hz.simple.1 hz.positive.ne'⟩

theorem interior_peaks_of_boundary [Palette] (hpath : PathOscillation) (hj : JoinContours) :
    InteriorPeaks := by
  filter_upwards [hpath,model_selection_if_oscillating,model_ae_phase_analytic]
    with ω hω hs ha
  filter_upwards [hs hω,eventually_gt_atTop 0] with q hq hp
  obtain ⟨z,hz,hchart,_⟩ := hq
  have hw := hj _ (ha 1) (limitPhase_origin _ _) (fun u _ => limitPhase_real _ _ u)
    q hp z hz hchart
  obtain ⟨c,hc,hd,hsym,t,ht,he,hi,hu,hp₁,hp₂,hh,hgap⟩ := hw
  subst z
  exact ⟨_,(ha 1).differentiableOn,fun x _ => limitPhase_real _ _ x,c,hc,hd,hsym,
    t,ht,hi,hu,hp₁,hp₂,hh,hgap⟩

theorem select_after_joining [Palette] (hpath : PathOscillation) (hj : JoinContours)
    (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2,
      b < model.real {ω | ∃ u v, PairAt (exponentialX ω) q j u v ∧
        chebU u (L-1) * chebCube v (L-3) < 0} :=
  select_interior (interior_peaks_of_boundary hpath hj) b hb

end Hopkins
