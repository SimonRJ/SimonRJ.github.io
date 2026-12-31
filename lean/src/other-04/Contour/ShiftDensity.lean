import Contour.ShiftPaid
import Contour.ShiftResidual

/-!
Pointwise and integrated comparisons of the actual density. The remaining
reference integrand uses the full low-frequency residual of the same row.
The result with an extended integral does not require a measurability
assumption on an arbitrary choice of reference nodes. Its right-hand
side is not asserted to be finite or small.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset UnitAddTorus
namespace Contour.Shift
open OPAC038
open Torus Torus.Chart Tilt Tilt.Sweep Tilt.Growth Tilt.Layout WindowLaw Outlier
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {M n u r x y : ℕ} {H C : ℝ} {f : ℕ → ℕ} {L row ks : List ℕ}

def replacement (p : Frame M H r) (d : ℕ) (f : ℕ → ℕ) (x : ℕ) (row ks : List ℕ)
    (Q : Param (rank row)) (U : T (rank row)) :=
  residual p f x row ks Q U * p.reference d f x

theorem Frame.density_paid (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M)
    (cap : 10737418240*(C+H+2) ≤ H^2) (p : Frame M H r) (out : 1 ≤ p.m)
    (Q : Param (rank row)) (U : T (rank row)) (split : Split (Q.radius U) U p.X p.s p.a p.A)
    (ks : List ℕ) :
    exp (C*Saddle.startBlock M*p.m) * ‖Chart.density n f row ks Q U‖ ≤
      exp (-((Saddle.startBlock M:ℝ)*p.m)) * replacement p (index u) f x row ks Q U := by
  rw [p.density (row:=row) split S hf e.estimates x ks,replacement,mul_left_comm,
    mul_left_comm (exp (-((Saddle.startBlock M:ℝ)*p.m)))]
  exact mul_le_mul_of_nonneg_left (p.paid h S g B hf e large size cap out)
    (residual_nonneg _ _ _ _ _ _ _)

end Contour.Shift
