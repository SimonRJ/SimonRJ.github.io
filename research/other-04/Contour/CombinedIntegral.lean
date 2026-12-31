import Contour.CofinalProducts
import Contour.Sector

/-!
Simultaneous angular loss at low frequencies and separated damping on the high
band. The last theorem applies at unbounded degrees, for one row per degree.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt

open Torus Torus.Chart WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
namespace Combined
open Damping Pairs Sweep

variable {r n K d s M : ℕ} {f : ℕ → ℕ} (ρ : Radii) (x : T r)
end Combined

namespace Combined
open Damping Pairs Sweep

variable {r n K d s M : ℕ} {f : ℕ → ℕ} (ρ : Radii) (x : T r)
end Combined

namespace Combined
open Damping Pairs Sweep

variable {r n K d s M u : ℕ} {f : ℕ → ℕ} {ρ : Radii} {x : T r}

theorem cutoff_disjoint (sam : Sampling d n M) :
    standard M < 2 * scale d ∧ 4 * scale d ≤ n := by
  have a := (cutoffs sam (standard_range (big_M sam))).2
  have b := sam.banded.1
  have j : 64*col ≤ scale d := by
    refine le_trans ?_ (scale_low d)
    refine (Nat.mul_le_mul_left _ sam.col_le).trans ?_
    rw [show 64 = 2^6 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := sam.big; omega)
  constructor
  · have := scale_pos d
    omega
  · have c := Nat.mul_le_mul_right (scale d) j
    change scale d^2 ≤ 16*(col*n) at b
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<16) col_pos)
    linarith only [b,c]

variable {row ks : List ℕ}

end Combined

namespace Combined
open Damping Sweep Sector
variable {r n K d s M u : ℕ} {f : ℕ → ℕ} {row ks : List ℕ}
end Combined

namespace Combined
open Damping Sweep Sector Torus.Spread Torus.Dominance
variable {n d M : ℕ} {f : ℕ → ℕ} {row ks : List ℕ}

open Growth Singletons Layout Reduction

end Combined

end Contour.Tilt
