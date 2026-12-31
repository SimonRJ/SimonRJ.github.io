import Contour.ShiftNarrow
import Contour.ShiftScale
import Contour.ShiftCost

/-!
The contribution of the top monomial is part of the comparison. The
difference between the high-frequency degree and the number of boxes
in the first block is retained, including its sign.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset UnitAddTorus
namespace Contour.Shift
open OPAC038
open Torus Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d J M n u r : ℕ} {H C : ℝ} {f : ℕ → ℕ}

/-- Absolute high-frequency product multiplied by the inverse monomial
on the equal-height top block, with a common rotation suppressed. -/
def topWeight (d J : ℕ) (f : ℕ → ℕ) (x : ℕ) (X s a : Fin N → ℝ) (Z : Fin r → ℂ) :=
  exp (-(x:ℝ) * ∑ i, s i) * rawProduct d J f X s a Z

theorem topWeight_nonneg (d J : ℕ) (f : ℕ → ℕ) (x : ℕ) (X s a : Fin N → ℝ)
    (Z : Fin r → ℂ) : 0 ≤ topWeight d J f x X s a Z :=
  mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => by positivity)

theorem weight_eq (pn : 0 < N) (d J : ℕ) (f : ℕ → ℕ) (x : ℕ) (X s a : Fin N → ℝ)
    (Z : Fin r → ℂ) :
    topWeight d J f x X s a Z =
    exp ((bandDegree d J f - (N:ℝ)*x)*avg s) *
      bandProduct d J f X (liftShift s) (liftShift a) (rescale s Z) := by
  rw [topWeight,raw_eq,← mul_assoc,← exp_add,← avg_mul pn]
  congr 2
  ring

theorem raw_narrow (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (g : Estimates (index u) f) (pos : 0 < H) (size : H ≤ Saddle.T M)
    (U : T (Saddle.startBlock M)) (w : rad U ≤ radius M H/16)
    {s t a b : Fin (Saddle.startBlock M) → ℝ}
    (mv : Moves (inside (radius M H) U) (2*π*radius M H) s t a b)
    (hr : r ≤ M) {A B : Fin r → ℂ}
    (hA : ∀ i, ‖A i‖ ≤ exp (-(3*(rt M)^(-(2:ℝ)/3)/4)))
    (hB : ∀ i, ‖B i‖ ≤ exp (-(3*(rt M)^(-(2:ℝ)/3)/4))) :
    let R := radius M H
    let I := inside R U
    let X := offsets R U
    bandProduct (index u) (standard M) f X (liftShift s) (liftShift a) (rescale s A) ≤
      exp (exponent (index u) (standard M) f R X I + 1/(rt M)) *
      bandProduct (index u) (standard M) f (Outlier.replace X I)
        (liftShift t) (liftShift b) (rescale t B) := by
  intro R I X
  have c : Cut R := top_cut h S pos size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  have active : Active R U :=
    active_of_lt pn (w.trans_lt (by change R/16 < R/8;linarith [c.pos]))
  exact band_compare h S g pn (of_active c active) (top_small h S pos size)
    (fun k _ => mv.liftShift k) hr _ _ (top_rescale pn h S pos size mv.actualRad hA)
    (top_rescale pn h S pos size mv.refRad hB)

/-- Keep a full unit of exponential decay per label per node in
addition to an arbitrary charge C. -/
theorem absorb_error {m : ℕ} (pn : 0 < N) (pm : 1 ≤ m)
    (big : 1 ≤ M)
    {D : ℝ} (pd : 0 < D) (cap : D*(C+H+2) ≤ H^2) :
    C*N*m + (-((m:ℝ)*N*H^2)/D + 1/(rt M) + m*N*H) ≤ -((N:ℝ)*m) := by
  have h1 : 1 ≤ (m:ℝ)*N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast pm) (by exact_mod_cast pn)
  have big' : (1:ℝ) ≤ rt M := by exact_mod_cast rt_le big
  have b : 1/(rt M) ≤ 1 := (div_le_one (by linarith only [big'])).mpr big'
  have s := mul_le_mul_of_nonneg_left ((le_div_iff₀' pd).mpr cap)
    (show 0 ≤ (m:ℝ)*N by positivity)
  rw [← mul_div_assoc] at s
  rw [neg_div]
  linarith only [s,b,h1]

end Contour.Shift
