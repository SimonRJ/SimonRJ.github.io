import Contour.ShiftExterior
import Contour.ShiftField
import Contour.ShiftDepth
import Contour.ShiftDensity
import Contour.ShiftDisc

/-!
Averaging the new integral bound without a worst-profile estimate.

The loss below is a real number evaluated using only the absolute
integrals and the fixed row. It has no tests of character signs. The
counting margin is 34 profiles per thousand of all columns, after
reserving one per thousand for the joint selection. The final numerical
inequality on the mean has not been proved.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real UnitAddTorus
namespace Contour.Shift
open OPAC038
open Torus Torus.Chart Torus.Dominance Tilt Tilt.Sweep Tilt.Growth Tilt.Layout
open WindowLaw Outlier Clipped Singletons Reduction
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

structure Sample where
  u : ℕ
  n : ℕ
  M : ℕ
  L : List ℕ
  h : Saddle.threshold ≤ u
  S : Sampling (index u) n M
  g : Recipe M L
  x : ℕ
  y : ℕ
  fit : Built n (plan g (Saddle.analyticHeights h S g)) x y

namespace Sample

variable (a : Sample)
def fittedPlan := plan a.g (Saddle.analyticHeights a.h a.S a.g)
def row := a.fittedPlan.row a.x a.y
def tail := a.fittedPlan.b :: Tilt.Layout.counts a.fittedPlan.rest
def ks := Saddle.startBlock a.M :: a.tail
def Q := Pivot.path a.M a.ks (rank a.row)
theorem len : a.ks.sum = rank a.row := a.fit.len
theorem same : EqualBlock.matchesAt (Character.target a.row) 0 a.ks := a.fit.same
theorem front : Saddle.startBlock a.M ≤ rank a.row := Mollify.top_le a.fit
theorem rank_pos : 0 < rank a.row :=
  (show 0 < Saddle.startBlock a.M by unfold Saddle.startBlock;positivity).trans_le a.front
theorem rest : rank a.row-Saddle.startBlock a.M ≤ a.M := by
  have z : rank a.row ≤ a.M := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (by rw [sq];exact a.fit.upper)
  exact (Nat.sub_le _ _).trans z
theorem large : (10:ℝ)^11 ≤ Saddle.T a.M := by
  linarith only [Saddle.large a.h a.S]
def outside := exterior a.front (10^11)
def core (f : ℕ → ℕ) := Phase.region a.M a.n f a.row a.ks
def mass (f : ℕ → ℕ) (A : Set (T (rank a.row))) :=
  ∫ U in A, ‖Chart.density a.n f a.row a.ks a.Q U‖
theorem positive (f : ℕ → ℕ) : 0 < a.mass f (a.core f) :=
  Phase.positive f a.S a.len a.same a.rank_pos

end Sample
end Contour.Shift
