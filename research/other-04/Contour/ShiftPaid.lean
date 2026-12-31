import Contour.ShiftFrame
import Contour.ShiftDegree
import Contour.ShiftWidePay

/-!
One comparison for all top outlier configurations on a single fitted
row. The two cases have the same reference convention, normalisation
and exponent. The low modes and all non-top factors lie outside it.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset UnitAddTorus
namespace Contour.Shift.Frame
open OPAC038
open Torus Tilt Tilt.Sweep Tilt.Moments Tilt.Growth Tilt.Layout Outlier Clipped
variable {M n u r x y : ℕ} {H C : ℝ} {f : ℕ → ℕ} {L : List ℕ}

theorem combined (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (hf : Profile n f) (g : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M) (p : Frame M H r) :
    touched M p.X p.s p.a p.I *
      bandProduct (index u) (standard M) f p.X (liftShift p.s) (liftShift p.a) (rescale p.s p.A) ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 + 1/(rt M)) *
      bandProduct (index u) (standard M) f (Outlier.replace p.X p.I)
        (liftShift p.t) (liftShift p.b) (rescale p.t p.B) := by
  rcases p.geometry with ⟨U,w,eX,eI⟩|⟨w,eI,et,eb⟩
  · exact narrow_charge h S hf g.estimates (by linarith) size p U w eX eI
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have pos : 0 < H := by linarith
  have z := wide_paid h S hf g large size p.X w p.s p.a p.mv.actualRad p.mv.actualArg
    p.hr (rescale p.s p.A) (rescale p.t p.B)
    (top_rescale pn h S pos size p.mv.actualRad p.depthA)
    (top_rescale pn h S pos size p.mv.refRad p.depthB)
  have ref : Outlier.replace p.X p.I = 0 := by ext i;simp [Outlier.replace,eI]
  have eq : liftShift (0 : Fin (Saddle.startBlock M) → ℝ) = 0 := by
    funext k i;simp [liftShift]
  have card : p.m = Saddle.startBlock M := by simp [m,eI]
  rw [ref,card,eI,← sq (Saddle.startBlock M:ℝ),et,eb,eq]
  rwa [et] at z

theorem fitted (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M) (p : Frame M H r) :
    p.actual (index u) f x ≤
      exp (-((p.m:ℝ)*Saddle.startBlock M*H^2)/10737418240 +
        1/(rt M) + p.m*Saddle.startBlock M*H) * p.reference (index u) f x :=
  charged_transfer p (combined h S hf e large size p)
    (degree_payment h S g B hf e.estimates (by linarith) p.mv)

/-- All directed top Weyl factors touching a replaced label are included
in actual. At least one label must change to absorb the cost 1/M. -/
theorem paid (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Recipe M L) (B : Built n (plan g (Saddle.analyticHeights h S g)) x y)
    (hf : Profile n f) (e : Sweep.Regular (index u) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M)
    (cap : 10737418240*(C+H+2) ≤ H^2) (p : Frame M H r) (nonempty : 1 ≤ p.m) :
    exp (C*Saddle.startBlock M*p.m) * p.actual (index u) f x ≤
      exp (-((Saddle.startBlock M:ℝ)*p.m)) * p.reference (index u) f x := by
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have big : 1 ≤ M := by have := big_M S;omega
  apply (mul_le_mul_of_nonneg_left (fitted h S g B hf e large size p) (exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (absorb_error pn nonempty big (by norm_num) cap)) (ref_nn _ _ _ _)

end Contour.Shift.Frame
