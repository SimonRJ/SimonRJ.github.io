import Contour.OutsideGeometry
import Contour.FittedEstimates
import Contour.WeightedChords
import Contour.HighBoth
import Contour.SpinMean
import AsymptoticScale
import AsymptoticDivisor
import LimitIntegrals
import SchurCriterion
import Contour.Assembly
import VirtualDegree
import VirtualAction
import FermionGram
import LimitContour

/-! One pointwise inequality before centring and the local slice
identity imply the actual sign comparison. No global integral or
inequality for character values appears in the hypothesis. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Tilt Tilt.Growth Tilt.Sweep WindowLaw Reduction
variable {a : Sample} {C c : ℝ} {f : ℕ → ℕ} {p : Pieces a}

namespace Geometry
variable (g : Geometry a)

/-- The exterior test uses the same uncentred scalar as the slice identity.
The reference function here is determined entirely by the angular scales,
the labelled boxes and the clipped centre. -/
def Saving (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-6 * Iterated.price (a:=a) (g.deleted x)) * g.scale c * g.reference x

theorem uncentred_tail (sl : Slices f g.D C g.L g.t c g.scales p)
    (sm : Small a (chargeConstant C)) (h : g.Saving f c) :
    (∫ z in g.coreᶜ, ‖rawF a f g.D (rank_eq a) z‖) ≤
      2/(rt a.M)^2 * g.mass (sliceScale c g.L p) := by
  apply g.raw_bound (sliceScale_pos _ _ sl.scale)
  filter_upwards [h] with x hx
  intro he
  obtain ⟨J,⟨hj,hJ⟩,_⟩ := (cell_cover g.D g.radii _).mp he
  change g.deleted x = J at hJ
  subst J
  have r := sl.price_bound g.large sm hj
  have v : exp (-(Iterated.price (a:=a) (g.deleted x))/2) * g.scale c ≤
      g.scale (sliceScale c g.L p) := by
    have sp : 0 < ∏ i, g.scales i := prod_pos fun i _ => g.hs _
    have tp := g.ht
    unfold scale massScale
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left r (by positivity)
  refine (hx he).trans (mul_le_mul_of_nonneg_right ?_ (g.reference_nonneg x))
  apply le_trans _ (mul_le_mul_of_nonneg_left v (exp_pos _).le)
  rw [← mul_assoc,← exp_add,show ∀ w : ℝ, -(11/2)*w + -w/2 = -6*w by intro w;ring]

def central_estimate (sl : Slices f g.D C g.L g.t c g.scales p)
    (sm : Small a (chargeConstant C)) (tie : Tied g.D g.scales)
    (hf : Profile a.n f) (one : 1 ≤ f 1) :
    Central (rawF a f g.D (rank_eq a)) g.core (g.mass (sliceScale c g.L p)) := by
  have he := sl.logEstimate
  have hb := charge_pos sl.positive
  have hc := sliceScale_pos p g.L sl.scale
  have hw : ∀ i, g.scales i * g.L ≤ 1/2 := fun i => (g.hw _).trans (by norm_num)
  let data := from_factors f g.D g.t g.scales (sliceScale c g.L p) (byBlock a)
    (he.canonical hb g.large) hb sm g.ht (fun _ => g.hs _) hc g.db hw
    (he.factors hb g.large hc tie hf one)
  exact data.normalise.central hb sm

theorem main_mass (sl : Slices f g.D C g.L g.t c g.scales p)
    (sm : Small a (chargeConstant C)) (tie : Tied g.D g.scales)
    (small : g.D.Small) (hf : Profile a.n f) (one : 1 ≤ f 1) (h : g.Saving f c) :
    MainMass (rawF a f g.D (rank_eq a)) (Stage.pair (g.D.contour (rank_eq a)))
      g.core (g.mass (sliceScale c g.L p)) ((rank a.row:ℝ)^2) := by
  have q := g.mass_pos (sliceScale_pos p g.L sl.scale)
  obtain ⟨l,r⟩ := (g.central_estimate sl sm tie hf one).bounds q.le
  have total := Stage.moments_AB a.n f a.row a.ks (g.D.contour (rank_eq a)) a.len a.same
  have hn := g.D.global_nodes (rank_eq a) small
  refine ⟨q,sq_nonneg _,g.D.core_measurable _,total.1,total.2.1,l,r,?_,?_,?_⟩
  · have hm : (64:ℝ) ≤ rt a.M := by
      have m := big_M a.S
      exact_mod_cast rt_le (by omega : 64 ≤ a.M)
    have b : (2000:ℝ) * (2/(rt a.M)^2) ≤ 1 := by
      have ma : 0 < (rt a.M) := by linarith
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [hm]
    refine (mul_le_mul_of_nonneg_left (g.uncentred_tail sl sm h) (by norm_num : (0:ℝ) ≤ 2000)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right b q.le).trans_eq (one_mul _)
  · intro z hz
    have near := g.D.box_cluster (rank_eq a) small z
      (g.D.core_sub_box (w:=g.radii) g.dn (fun _ => g.hw _) hz)
    exact probe_central _ _ (fun i => (hn z i).1) near
  · intro z
    exact probe_global _ _ (fun i => (hn z i).1) (fun i => (hn z i).2)

end Geometry

/-- The two local inputs for each eligible column are the slice identity
with its error bounds, and the saving at a single exterior configuration.
Neither input includes a choice of volume maps or majorants. -/
def LocalInputs (a : Sample) (C : ℝ) (f : ℕ → ℕ) : Prop :=
  ∃ (g : Geometry a) (c : ℝ) (p : Pieces a),
    g.D.Small ∧ Tied g.D g.scales ∧ Slices f g.D C g.L g.t c g.scales p ∧ g.Saving f c

theorem comparison (sm : Small a (chargeConstant C)) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) (inp : LocalInputs a C f) :
    Comparison a.n a.row a.ks f := by
  obtain ⟨g,c,p,small,tie,sl,h⟩ := inp
  exact compare_of_stage (g.D.contour (rank_eq a)) a.len a.same
    (g.main_mass sl sm tie small hf reg.singleton h)

end Contour.Torus.Iterated.Fitted.Outside

