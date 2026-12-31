import Contour.SparseDensity
import Contour.HighWide
import Contour.HighNarrow

/-!
# Distant-point savings on either geometry

A count satisfying FarCase may be chosen separately for each frame.
For the wide case it refers to wrapped differences from a minimiser of
the capped square sum. The conclusions also apply to an externally
specified minimiser, so integration need not use the default choice.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset UnitAddTorus
namespace Contour.Torus.Iterated.Bands
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated
open Tilt Tilt.Sweep Tilt.Moments Tilt.Growth Shift Outlier Clipped

variable {M m : ℕ} {H : ℝ} {f : ℕ → ℕ}

/-- The two possible geometric interpretations of a distant-label count. -/
def FarCase (p : Frame M H m) (b : ℕ) : Prop :=
  (∃ U : T (Saddle.startBlock M), rad U ≤ radius M H/16 ∧
    p.X = offsets (radius M H) U ∧ p.I = inside (radius M H) U ∧
    b = (farSet M p.X p.I).card) ∨
  (∃ j, PivotMinimum M p.X j ∧ radius M H/16 < rad (turns p.X) ∧
    p.I = ∅ ∧ p.t = 0 ∧ p.b = 0 ∧ b = (farSet M (pivotOffsets p.X j) ∅).card)

variable (a : Sample) (p : Frame a.M H m)

/-- For any count with the specified geometry the same common saving
    survives restoration of both means and the top height factor. -/
theorem high_given (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T a.M) {b : ℕ} (hcase : FarCase p b) :
    p.actual (index a.u) f a.x ≤
      exp (highBill p - (b:ℝ)*rt a.M/(274877906944*(col:ℝ)^2*Saddle.startBlock a.M)) *
        p.reference (index a.u) f a.x := by
  rcases hcase with ⟨U,w,eX,eI,rfl⟩|⟨j,best,w,eI,et,eb,rfl⟩
  · exact Frame.fitted_narrow_far a.h a.S a.g a.fit hf reg
      (by linarith only [large]) size p U w eX eI
  have pn : 0 < Saddle.startBlock a.M := by unfold Saddle.startBlock; positivity
  have pos : 0 < H := by linarith only [large]
  have z := wide_paid_far a.h a.S hf reg large size p.X j best w p.s p.a
    p.mv.actualRad p.mv.actualArg p.hr (rescale p.s p.A) (rescale p.t p.B)
    (top_rescale pn a.h a.S pos size p.mv.actualRad p.depthA)
    (top_rescale pn a.h a.S pos size p.mv.refRad p.depthB)
  refine Frame.charged_transfer_with_gain p
    ((farSet a.M (pivotOffsets p.X j) ∅).card * (rt a.M) / (274877906944*(col:ℝ)^2*Saddle.startBlock a.M))
    ?_ (degree_payment a.h a.S a.g a.fit hf reg.estimates pos p.mv)
  have ref : Outlier.replace p.X p.I = 0 := by ext i; simp [Outlier.replace,eI]
  have eq : liftShift (0 : Fin (Saddle.startBlock a.M) → ℝ) = 0 := by
    funext k i; simp [liftShift]
  have card : p.m = Saddle.startBlock a.M := by simp [Frame.m,eI]
  rw [ref,card,eI,← sq (Saddle.startBlock a.M:ℝ),et,eb,eq]
  rw [et] at z
  apply z.trans
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (band_nonneg _ _ _ _ _ _ _)
  apply add_le_add_right
  apply sub_le_sub_left
  have cp : 0 < (col:ℝ)^2 := pow_pos (by exact_mod_cast col_pos) 2
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
      (Nat.cast_nonneg _))

end Contour.Torus.Iterated.Bands
