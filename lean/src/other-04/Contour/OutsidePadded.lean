import Contour.OutsideScale
import Contour.OutsideTopScale
import Contour.OutsideLaterScale

/-! All Jacobians for changing real coordinates are discharged by the
scale floors. The only Jacobian in the remaining comparison is the
complex contour derivative already present in rawF. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Tilt Tilt.Sweep Tilt.Growth WindowLaw
variable {a : Sample} {f : ℕ → ℕ} {c C : ℝ}

namespace Geometry
variable (g : Geometry a)

def unscaled (J : Deleted a) : Marginal a :=
  Fin.cons (α:=fun i : Fin (a.tail.length+1) => T (width a i) → ℝ)
    (rawTopChoice g.D g.L g.t (1/2304) J)
    (fun i => rawLaterChoice a g.L (g.s i) (1/2304) J i)

def paddedProduct (x : Circles a) := ∏ i, g.unscaled (g.deleted x) i (x i)

def Floors : Prop :=
  1/(rt a.M)^3 ≤ g.t ∧ ∀ i, 1/(rt a.M)^3 ≤ g.s i

theorem unscaled_nn (J : Deleted a) (i : Index a) (x : T (width a i)) :
    0 ≤ g.unscaled J i x := by
  induction i using Fin.cases with
  | zero => exact rawTopChoice_nn g.D g.L g.t (1/2304) J x
  | succ i => exact rawLaterChoice_nonneg a g.L (g.s i) (1/2304) J i x

theorem unscaled_bound (lb : g.Floors) (J : Deleted a) (i : Index a) (x : T (width a i)) :
    g.unscaled J i x ≤ exp (fee a J i) * g.fullScale i * g.factors J i x := by
  induction i using Fin.cases with
  | zero =>
    have low := scale_floor a (List.get_mem a.fittedPlan.ks (first a)) lb.1
    exact rawTopChoice_le g.D J g.ht low x
  | succ i =>
    have hk : laterDim a i ∈ a.fittedPlan.ks :=
      (suffix_size a i).symm ▸ List.get_mem a.fittedPlan.ks i.succ
    exact rawLaterChoice_le (a:=a) J i (g.hs i) (scale_floor a hk (lb.2 i)) x

theorem volume_cost (lb : g.Floors) (hc : 0 ≤ c) (x : Circles a) :
    c * g.paddedProduct x ≤ exp (Iterated.price (a:=a) (g.deleted x)) * g.scale c * g.reference x :=
  g.pay_volume (g.deleted x) x c hc _ (fun i => g.unscaled_nn _ i (x i))
    (fun i => g.unscaled_bound lb _ i (x i))

def Padded (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-7 * Iterated.price (a:=a) (g.deleted x)) * (c * g.paddedProduct x)

theorem saving (lb : g.Floors) (hc : 0 ≤ c) (h : g.Padded f c) : g.Saving f c := by
  filter_upwards [h] with x hx
  intro he
  refine (hx he).trans ((mul_le_mul_of_nonneg_left (g.volume_cost lb hc x) (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,← exp_add,show ∀ w : ℝ, -7*w+w = -6*w by intro w;ring]

theorem integrated_padded {p : Pieces a} (sl : Slices f g.D C g.L g.t c g.scales p)
    (sm : Small a (chargeConstant C)) (lb : g.Floors) (h : g.Padded f c) :
    (∫ z in g.coreᶜ, ‖rawF a f g.D (rank_eq a) z‖) ≤
      2/(rt a.M)^2 * g.mass (sliceScale c g.L p) :=
  g.uncentred_tail sl sm (g.saving lb sl.scale.le h)

end Geometry

end Contour.Torus.Iterated.Fitted.Outside

