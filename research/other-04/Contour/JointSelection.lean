import ArcComparison
import Contour.CofinalProfiles

/-!
Dyadic windows for the radii and cutoffs in the angular tests.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt

variable [Setup]

namespace Sweep
open Arc Comparison

def index (u : ℕ) := 4096*u
def start (u : ℕ) := 2^u
def reach (d : ℕ) := 2^(6*d)
def lowerExp (d : ℕ) := 5*d+d/2
def radii (d : ℕ) (q : ℝ) : Prop :=
  1 ≤ (2:ℝ)^(lowerExp d)*(1-q) ∧ (2:ℝ)^(2*d)*(1-q) ≤ 1

variable {u d L N K : ℕ} {q : ℝ}

theorem pow_mono (a b : ℕ) (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem fit (h : 64 ≤ u) :
    start u ≤ reach (index u) ∧ 1000*reach (index u) ≤ scale (index u) := by
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by unfold index; omega : u ≤ 6*index u)
  · have e := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold index; omega : 10+6*index u ≤ 8*index u)
    rw [pow_add] at e
    have l := scale_low (index u)
    unfold reach
    omega

end Sweep

end Contour.Tilt
