import Contour.OutsideDefect
import Contour.SpinIntegralPair
import Contour.SpinTelescope

/-!
# A sufficient analytic statement and the cofinal quantifiers

The input below is an explicit obligation, not an axiom. No result in
this file supplies an inhabitant of UniformContour. A single cutoff M₀
and a single constant C must work before selecting the fitted sample.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real UnitAddTorus
open scoped ComplexConjugate
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {c C : ℝ}

/-- Inputs at a nonzero exterior point. β is the affine slope of
the top variation. The reflection identity is needed at ±1 only. -/
def Geometry.AnalyticAt (g : Geometry a) (G : Circles a → ℝ) (c : ℝ) (x : Circles a) : Prop :=
  ∃ (L : LogPairs a) (P : Index a → ℂ) (E β z : ℂ) (t A : ℝ),
    (∀ i v w, v ∈ deletedIn a (g.deleted x) i ∨ w ∈ deletedIn a (g.deleted x) i →
       ‖L i v w‖ ≤ 1/2) ∧
    (∀ i, ‖P i‖ ≤ (g.records x i).fluct / 4608) ∧
    ‖E‖ ≤ g.fluctTotal x / 4608 ∧
    z - β = conj (z + β) ∧
    G x ≤
      exp (-8 * Iterated.price (a:=a) (g.deleted x)) * A ∧
    A = c * g.Wret x *
      ‖Complex.exp (β*t + ((g.Gsq x/2:ℝ):ℂ) + (∑ i, P i) + E - defect a (g.deleted x) L)‖

def Geometry.AnalyticOutside (g : Geometry a) (G : Circles a → ℝ) (c : ℝ) : Prop :=
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    G x ≠ 0 →
    (∀ i, Function.Injective (x i)) → g.AnalyticAt G c x

theorem Geometry.padded_of_analytic (g : Geometry a)
    {G : Circles a → ℝ} (inj : ∀ x, G x ≠ 0 → ∀ i, Function.Injective (x i))
    (hc : 0 < c) (h : g.AnalyticOutside G c) :
    g.PaddedBy G c := by
  apply g.padded_of_distinct inj hc.le
  unfold Geometry.AnalyticOutside at h
  filter_upwards [h] with x hx
  intro he hz hi
  obtain ⟨L,P,E,β,z,t,A,hL,hP,hE,hzβ,loss,idA⟩ := hx he hz hi
  exact g.equation29 (f:=fun _ => 0) x hc.le L hL P E β t hP hE (Spin.Rectangle.reflection hzβ).2 A (G x) loss idA

end Contour.Torus.Iterated.Fitted.Outside

