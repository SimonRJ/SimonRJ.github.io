import Contour.SliceCalibration
import Contour.ShiftAverage

/-!
The calibrated first-order error for all later blocks of a single
fitted plan. The height at level one includes the binary adjustment.
The same inequality also covers the remaining rounded heights.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Tilt.Sweep.ScaleSum
open OPAC038 OPAC038.Tilt
open Singletons
variable {d n M : ℕ}

theorem error_rate (S : Sampling d n M) :
    errorBound d M * 2^d ≤ 2*(scale d:ℝ) := by
  have h := S.big
  have p : 0 < (scale d:ℝ) := by exact_mod_cast scale_pos d
  have a : 0 < Saddle.alpha := by linarith only [Saddle.alpha_bounds.1]
  have low : (scale d:ℝ) ≤ Saddle.alpha * ((rt M)+Saddle.alpha * scale d) := by
    have q := mul_le_mul_of_nonneg_right Saddle.alpha_bounds.1 p.le
    have k := mul_le_mul_of_nonneg_right Saddle.alpha_bounds.1
      (by positivity : 0 ≤ (rt M)+Saddle.alpha * scale d)
    linarith only [q,k,rt_nonneg M]
  have v := Moments.small_power_error h (m:=0) (by decide)
  norm_num at v
  have t : (8:ℝ)*2^d ≤ scale d := by
    have z : 8 * 2^d ≤ scale d := by
      apply (Nat.mul_le_mul_right (2^d) (by decide : 8 ≤ 2^3)).trans
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega : 3+d ≤ 8*d)).trans (scale_low d)
    exact_mod_cast z
  have upper : rt M ≤ 5*(scale d:ℝ) := by
    have u : (M:ℝ) ≤ 4*(scale d:ℝ) := by exact_mod_cast S.scaleUpper
    have w : (1:ℝ) ≤ scale d := by exact_mod_cast scale_pos d
    linarith only [u,w,rt_high M]
  rw [errorBound,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*(scale d:ℝ)))
  have x1 := mul_le_mul_of_nonneg_right t p.le
  have x2 := mul_le_mul_of_nonneg_right upper (by positivity : (0:ℝ) ≤ 2^d)
  linarith only [v,x1,x2,mul_pos p p]

end Contour.Tilt.Sweep.ScaleSum

namespace Contour.Tilt.Saddle
open OPAC038 OPAC038.Tilt
open Sweep Sweep.ScaleSum Growth Singletons
variable {u n M R b l L H : ℕ} {t : List ℕ} {f : ℕ → ℕ}

end Contour.Tilt.Saddle
