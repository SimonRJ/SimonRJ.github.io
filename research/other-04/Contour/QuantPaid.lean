import Contour.OutsideZero
import Contour.QuantBands
import Contour.QuantDepthSplit

/-! Separate all high and low powers from the exact raw density.
The zero tests are performed on the original product before removing
any factor. -/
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

open Character Reflection EqualBlock
variable {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def outside : ℝ :=
  Bands.outsidePart a (p.physicalRadius U x) (p.physicalAngle U x)
    ((chart a (p.safe.widths.geom U).D (rank_eq a)).jac (pack a x))

def paid : ℝ :=
  let g := p.safe.widths.geom U
  scaledPairs (topTau a f) (g.frameX x) (p.frameRad U x) (p.frameArg U x) (g.frameI x) *
   exp (-(a.x:ℝ) * ∑ i, p.frameRad U x i) *
     ∏ e ∈ p.selected U x, p.crossFactor U x e

theorem outside_nonneg : 0 ≤ p.outside U x := by
  unfold outside Bands.outsidePart
  positivity

theorem trace_exact (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    let g := p.safe.widths.geom U
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ =
      p.outside U x *
      Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x) f (standard a.M) *
      Shift.rawProduct (index a.u) (standard a.M) f (g.frameX x)
        (p.frameRad U x) (p.frameArg U x) (p.laterA U x) := by
  intro g
  have h := (p.physical_split U x).high a.S hf reg.estimates
  rw [Bands.trace_formula (Bands.cutoff_pos a)]
  unfold physicalRadius physicalAngle at h ⊢
  simp only [rawF,chart,Stage.density,outside,Bands.outsidePart,physicalRadius,
    physicalAngle,Torus.weight,polynomial,norm_mul,norm_pow,g,h]
  unfold Bands.Rank
  ring

/-- The norm of the density after majorising its low traces. The high
traces and all other factors are exact. -/
def soft : ℝ :=
  p.outside U x * p.softTrace U x *
    Shift.rawProduct (index a.u) (standard a.M) f ((p.safe.widths.geom U).frameX x)
      (p.frameRad U x) (p.frameArg U x) (p.laterA U x)

theorem soft_nonneg : 0 ≤ p.soft U x := by
  have a := p.outside_nonneg U x
  have b := p.softTrace_nonneg U x
  unfold soft Shift.rawProduct
  positivity

theorem raw_le_soft (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    ‖rawF a f (p.safe.widths.geom U).D (rank_eq a) (pack a x)‖ ≤ p.soft U x := by
  rw [p.trace_exact U x hf reg]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.trace_le_soft U x reg)
    (p.outside_nonneg U x)) ?_
  unfold Shift.rawProduct
  positivity

/-- A collision inside one block annihilates the majorant as well. -/
theorem soft_injective (tie : Tied (p.safe.widths.geom U).D (p.safe.widths.geom U).scales)
    (x : Circles a) (hz : p.soft U x ≠ 0) (i : Index a) : Function.Injective (x i) := by
  intro j k h
  by_contra hne
  apply hz
  let g := p.safe.widths.geom U
  have w := g.wall_zero_of_collision tie i hne h
  have e := Spin.discriminants_split a.len (p.physicalRadius U x) (p.physicalAngle U x)
  have z : Spin.walls a.ks (p.physicalRadius U x) (p.physicalAngle U x) = 0 := w
  rw [z,zero_mul] at e
  have n := congrArg norm e
  rw [norm_mul,norm_zero] at n
  have o : p.outside U x = 0 := by
    unfold outside Bands.outsidePart
    rw [mul_assoc ‖mon _ _ _‖]
    exact mul_eq_zero_of_left (mul_eq_zero_of_right _ n) _
  rw [soft,o,zero_mul,zero_mul]

theorem density_paid : p.soft U x * p.paid U x = p.outside U x * p.bandActual U x := by
  unfold soft paid bandActual highActual
  dsimp only
  rw [topWeight]
  ring

theorem cross_pos (reg : Sweep.Regular (index a.u) a.M f) :
    0 < ∏ e ∈ p.selected U x, p.crossFactor U x e := by
  apply prod_pos
  intro e he
  have h := p.radialFactor_pos U x reg e he
  change 0 < 1 - ‖p.physicalNode U x e.1‖ / ‖p.physicalNode U x e.2‖ at h
  have d := norm_sub_norm_le (1:ℂ) (p.physicalNode U x e.1 / p.physicalNode U x e.2)
  rw [norm_one,norm_div] at d
  exact h.trans_le d

theorem paid_pos (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hz : p.soft U x ≠ 0) :
    0 < p.paid U x := by
  let g := p.safe.widths.geom U
  have ht : 0 < topTau a f := by
    have hp := topMoment_pos hf reg
    have hn : 0 < N a := by unfold N Saddle.startBlock; positivity
    unfold topTau; positivity
  refine mul_pos (mul_pos ?_ (exp_pos _)) (p.cross_pos U x reg)
  unfold scaledPairs
  refine prod_pos fun i _ => prod_pos fun j _ => ?_
  split
  · rename_i hit
    refine div_pos (norm_pos_iff.mpr ?_) ht
    intro bad
    have t : touched a.M (g.frameX x) (p.frameRad U x) (p.frameArg U x) (g.frameI x) = 0 := by
      unfold touched
      apply prod_eq_zero (mem_univ i)
      apply prod_eq_zero (mem_univ j)
      rw [if_pos hit,bad,norm_zero,zero_div]
    have mp : 0 < a.M := by have := big_M a.S;omega
    have k := (p.physical_split U x).vanish mp t
    have v : p.outside U x = 0 := by
      unfold outside Bands.outsidePart Bands.Rank
      rw [k,norm_zero,mul_zero,zero_mul]
    exact hz (by rw [soft,v,zero_mul,zero_mul])
  · exact one_pos

end PreparedColumn
end Contour.Torus.Iterated.Fitted.Outside

