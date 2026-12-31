import Contour.QuantRateSavedEstimate
import Contour.QuantVerified

/-! One threshold, one constant, and one normalization for the central
and padded calculations. Only suppression of the original product
relative to the modified product is used as an exterior input. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open ExteriorProduct
variable {R C : ℝ}

def Common (p : PreparedColumn a f R) (s : Solution a f R) (C : ℝ) : Prop :=
  let g := s.geometry p.safe.widths
  (∃ j : Spin.SeriesJet f g.D C R (topTurns a f) g.scales,
    j.scalar = normalization f s.U) ∧
    ∀ x : Circles a, s.expanded p.safe.widths x C

theorem common_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (s : Solution a f R),
        ∀ D : ℝ, C ≤ D → Common p s D := by
  obtain ⟨L,hL,m,H⟩ := central_series_uniform R hR
  obtain ⟨K,_,n,G⟩ := expansion_uniform R hR
  refine ⟨max L K,hL.trans_le (le_max_left _ _),m+n,?_⟩
  intro b hm g hg reg p s D le
  exact ⟨H b (by omega) g hg reg p s D ((le_max_left _ _).trans le),
    G b (by omega) g hg reg p s D ((le_max_right _ _).trans le)⟩

def UniformSuppression (R : ℝ) : Prop :=
  ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
    Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (s : Solution a f R),
      s.suppression p.safe.widths (p.soft s.U)

end Contour.Torus.Iterated.Fitted.Outside

