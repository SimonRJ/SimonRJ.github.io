import Contour.JointSelection
import Contour.SelectedMoments

/-!
# Calibration and the angular deficit

The deficit uses actual multiplicities with one singleton removed.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
variable [Setup]

namespace Sweep
variable {d n M L : ℕ} {f : ℕ → ℕ}

theorem half_decay {x : ℝ} (hx : 0 < x) : center x ≤ exp (-(x/2)) := by
  have h : x ≤ exp (x/2) - exp (-(x/2)) := by
    have int : IntervalIntegrable (fun t : ℝ => exp t + exp (-t)) volume 0 (x/2) :=
      (by fun_prop : Continuous (fun t : ℝ => exp t + exp (-t))).intervalIntegrable _ _
    have le := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ x/2)
      (intervalIntegrable_const (c:=(2:ℝ))) int
      (fun t _ => by linarith only [add_one_le_exp t,add_one_le_exp (-t)])
    have der : ∀ t ∈ Set.uIcc 0 (x/2),
        HasDerivAt (fun s => exp s - exp (-s)) (exp t + exp (-t)) t := by
      intro t _
      simpa using (hasDerivAt_exp t).sub ((hasDerivAt_id' t).neg.exp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der int,
      intervalIntegral.integral_const,smul_eq_mul,neg_zero] at le
    linarith only [le]
  have p : exp (-x) < 1 := exp_lt_one_iff.mpr (by linarith)
  rw [center,div_le_iff₀ (sub_pos.mpr p)]
  have v := mul_le_mul_of_nonneg_right h (exp_pos (-x)).le
  rw [sub_mul,← exp_add,show x/2 + -x = -(x/2) by ring] at v
  linarith only [v]

end Sweep

namespace Sweep
open Arc Comparison

variable {u d n M r K : ℕ} {f : ℕ → ℕ} {p q : ℝ}
def ceiling (r : ℕ) := (1+tol)*(r:ℝ)

/-- Exact multiplicity after removal of the final singleton. -/
def cycles (f : ℕ → ℕ) (k : ℕ) := if k = 1 then f k - 1 else f k

def term (z : C) (q : ℝ) (f : ℕ → ℕ) (S : ℕ → ℂ) (k : ℕ) : ℝ :=
  (cycles f k : ℝ) * q^k * Kernel.dist2 z k / (2*‖S k‖^2)

def deficit (z : C) (q : ℝ) (f : ℕ → ℕ) (S : ℕ → ℂ) (K : ℕ) :=
  ∑ i ∈ range K, term z q f S (i+1)

def reference (S : ℕ → ℂ) (K r : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ K → 0 < ‖S k‖ ∧ ‖S k‖ ≤ ceiling r

end Sweep

end Contour.Tilt
