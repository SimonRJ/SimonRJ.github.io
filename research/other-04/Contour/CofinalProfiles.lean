import Chord
import Contour.Setup

/-!
# The geometric scale and the tests on one column

The scale is an integer in a logarithmic block. The only information
about the degree is arithmetic, and the tests on a column are explicit.
-/
noncomputable section
open Finset Real
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
open Singletons
variable {N L : ℕ}

open Chord PartitionTail Reduction

variable [Setup]

def scale (d : ℕ) := Setup.scale d
def width (d : ℕ) := 8*(scale d)^2

theorem scale_low (d : ℕ) : 2^(8*d) ≤ scale d := Setup.low d
theorem scale_high (d : ℕ) : scale d ≤ 2^(8*d+d/100) := Setup.high d
theorem scale_pos (d : ℕ) : 0 < scale d := lt_of_lt_of_le (by positivity) (scale_low d)

theorem amp_floor : (1:ℝ)/1024 ≤ amp := by
  have e : exp 1 ≤ 3 := by
    have q := abs_le.mp (abs_exp_sub_one_sub_id_le (by norm_num : |(1:ℝ)|≤1))
    linarith
  have u := pow_le_pow_left₀ (exp_pos _).le e 4
  rw [← exp_nat_mul] at u
  norm_num at u
  unfold amp
  rw [exp_neg,← one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem adequate (d : ℕ) (h : 64 ≤ d) :
    (80+48*d)*1024^2 ≤ 2^d := by
  induction d,h using Nat.le_induction with
  | base => norm_num
  | succ d h ih => rw [pow_succ]; omega

theorem scale_big {d : ℕ} (h : 64 ≤ d) :
    16*threshold ≤ scale d ∧ d < scale d := by
  have a : 2^64 ≤ scale d := (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ 8*d)).trans (scale_low d)
  have b : 16*threshold ≤ 2^64 := by unfold threshold PartitionTail.slack; decide
  exact ⟨b.trans a,(Nat.lt_two_pow_self (n:=d)).trans_le
    ((Nat.pow_le_pow_right (by decide) (by omega : d≤8*d)).trans (scale_low d))⟩

/-- Arithmetic data only. The degree is the exact square of the real scale. -/
structure Sampling (d n M : ℕ) : Prop where
  big : 64 ≤ d
  banded : band (scale d) n
  scaleLower : scale d ≤ 5*M
  scaleUpper : M ≤ 4*scale d
  large : threshold ≤ M
  lowerSquare : M*M ≤ n
  upperSquare : n ≤ M*M+2*M
  root : rt M ^ 2 = (n:ℝ)

theorem Sampling.rt_upper {d n M : ℕ} (S : Sampling d n M) : rt M ≤ 4*(scale d:ℝ) := by
  have b : (n:ℝ) ≤ 8*(scale d:ℝ)^2 := by exact_mod_cast S.banded.2
  rw [← S.root] at b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [b,sq_nonneg (scale d:ℝ)]

theorem Sampling.rt_lower {d n M : ℕ} (S : Sampling d n M) : (scale d:ℝ) ≤ 5*rt M := by
  have a : (scale d:ℝ) ≤ 5*M := by exact_mod_cast S.scaleLower
  linarith only [a,rt_low M]

def factor (d : ℕ) : ℝ := 81+48*(d:ℝ)

structure Estimates (d : ℕ) (f : ℕ → ℕ) : Prop where
  cap : ∀ k : ℕ, (k:ℝ)*f k ≤ (scale d:ℝ)*(1+factor d)
  absent : ∀ k : ℕ, (scale d:ℝ)*(1+factor d)<k → f k = 0
  abel : ∀ j : ℕ, 0 < j → j ≤ width d →
    |(weight j f : ℝ) - j*(scale d:ℝ)| ≤
      (scale d:ℝ)*√(j:ℝ)*factor d + (j:ℝ)^2
  exactCenter : ∀ j : ℕ, 0 < j → j ≤ width d →
    |(weight j f : ℝ) - scale d*partialMean (scale d) j| ≤
      (scale d:ℝ)*√(j:ℝ)*factor d
  angular : ∀ (z : Chord.Circle) (s : ℕ), 2^d ≤ s → s ≤ scale d →
    amp*scale d*(level s z.val)^2 ≤ 131072 *
      ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2

end Contour.Tilt
