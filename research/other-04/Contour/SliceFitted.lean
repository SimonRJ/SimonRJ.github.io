import Contour.SliceHeights
import Contour.SliceRelative
import Contour.ShiftLabels

/-!
A single choice of the fitted integer row precedes the choice of the
cycle profile. These are estimates for its height residuals and compact
reference integrals. Identification with the actual torus density and
the global sign comparison are separate tasks.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real
namespace Contour.Shift.Sample
open OPAC038
open Tilt Tilt.Sweep Tilt.Growth Tilt.Layout Singletons
open Compact.Slice
variable (a : Sample)

theorem all_large {k : ℕ} (hk : k ∈ a.fittedPlan.ks) : 16 ≤ k := by
  have t := Labels.fitted_lower a.h a.S a.g
    (Saddle.analyticHeights a.h a.S a.g) k hk
  have u : (16:ℝ) ≤ k := by
    linarith only [t,show (10:ℝ)^11 ≤ log (rt a.M) from a.large]
  exact_mod_cast u

theorem block_box {k p m : ℕ} (hk : k ∈ a.fittedPlan.ks)
    (eq : p+m = k) (pos : 1 ≤ m) {R t : ℝ} (big : 10^6 ≤ R)
    (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
    (∫ x in Compact.Slice.cube p R, Compact.Slice.weight k x *
      exp (t*(padded k m R x)^2)) ≤ exp (4*(k:ℝ)*m) *
      (∫ x in Compact.Slice.cube k (R/64), Compact.Slice.weight k x) :=
  box_relative (a.all_large hk) eq pos big lo hi

theorem top_slice {d m : ℕ} (eq : d+1+m = Saddle.startBlock a.M) (pos : 1 ≤ m)
    (near : 9*Saddle.startBlock a.M ≤ 10*(d+1))
    {R s t : ℝ} (big : 10^6 ≤ R) (hs : |s| ≤ R*m) (lo : 0 ≤ t) (hi : t ≤ 1/2304) :
    let N := Saddle.startBlock a.M
    exp (s^2/2) * (∫ v in level d s R, Compact.Slice.weight N (restorePair (s,v)) *
       exp (t*(padded N m R (restorePair (s,v)))^2)) ≤
      exp (4*(N:ℝ)*m) * (∫ v in sectionBox (N-1) (R/32),
        Compact.Slice.weight N (restorePair (0,v))) := by
  have z : Saddle.startBlock a.M ∈ a.fittedPlan.ks := List.mem_cons_self
  exact trace_relative (a.all_large z) eq pos near big hs lo hi

end Contour.Shift.Sample
