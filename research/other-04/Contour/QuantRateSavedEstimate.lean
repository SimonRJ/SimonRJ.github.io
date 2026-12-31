import Contour.QuantRateSeries
import Contour.QuantRateSavedAction
import Contour.QuantRatePaddedSlices
import Contour.QuantTransfer

/-! Pointwise expansion at the central reference. Only the slice estimates
are needed here. No auxiliary joint kernel representation is assumed. -/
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

namespace Solution
variable (s : Solution a f R) (w : Widths a f R) (x : Circles a)

def expanded (C : ℝ) : Prop :=
  let g := s.geometry w
  ∃ (P : Index a → ℂ) (E : ℂ),
    (∀ i, ‖P i‖ ≤ C * step a.M * (g.records x i).fluct) ∧
    ‖E‖ ≤ C * step a.M * g.fluctTotal x ∧
    action s w x = Formula.referenceAction f s.U +
      s.slope (first a) * (((N a:ℝ) * (g.firstData x).trace:ℝ):ℂ) +
      (((g.Gsq x/2:ℝ):ℂ) + (∑ i, P i) + E)

def suppression (G : Circles a → ℝ) : Prop :=
  let g := s.geometry w
  ∀ᵐ y : Circles a, pack a y ∈ g.coreᶜ →
    G y ≠ 0 → (∀ i, Function.Injective (y i)) →
    G y ≤
      exp (-8*Iterated.price (a:=a) (g.deleted y)) * ‖modified s w y‖

theorem exterior_of_suppression {G : Circles a → ℝ} (p : PreparedColumn a f R)
    (e : ∀ y, s.expanded w y C) (h : s.suppression w G) :
    s.Exterior w G C (normalization f s.U) := by
  unfold Exterior
  unfold suppression at h
  dsimp only at h ⊢
  filter_upwards [h] with y hy
  intro he hz hi
  obtain ⟨P,E,hP,hE,act⟩ := e y
  refine ⟨P,E,hP,hE,(hy he hz hi).trans_eq ?_⟩
  rw [Saved.modified_norm s w p y,act,normalization]
  simp only [Complex.add_re,pure_trace (s.pureSlope _),Complex.ofReal_re]
  rw [show ∀ b q r t u : ℝ, b + 0 + (q+r+t) - u = b + (q+r+t-u) by intros;ring, Real.exp_add]
  ring

end Solution

theorem expansion_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (s : Solution a f R),
        ∀ D : ℝ, C ≤ D → ∀ x : Circles a, s.expanded p.safe.widths x D := by
  obtain ⟨L,hL,m,H⟩ := PaddedLog.slices_uniform R hR
  obtain ⟨n,G⟩ := controls_uniform R hR
  obtain ⟨t,T⟩ := fitted_domain (1000*R) (by linarith)
  refine ⟨L,hL,m+n+t,?_⟩
  intro b hm g hg reg p s D le x
  let w := p.safe.widths
  have c := G b (by omega) g hg reg p
  have d := T b (by omega) (Bands.sharp_rank b) g hg reg
  have a₁ := mul_le_mul_of_nonneg_right le (step_range b).1.le
  obtain ⟨P,E,hP,hE,e⟩ := H b (by omega) g hg reg s w x
  refine ⟨P,E,fun i => (hP i).trans (mul_le_mul_of_nonneg_right a₁
    ((s.geometry w).records x i).fluct_nn),
    hE.trans (mul_le_mul_of_nonneg_right a₁ ((s.geometry w).all_fluct x)),?_⟩
  rw [Formula.saved_action s w c d x,e]

end Contour.Torus.Iterated.Fitted.Outside

