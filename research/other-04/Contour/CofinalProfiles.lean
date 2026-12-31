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

theorem col_wide {d : ℕ} (h : (1024*col)^4 ≤ d) : 4096*col ≤ d := by
  have a := col_pos
  refine le_trans ?_ h
  calc 4096*col ≤ (1024*col)^2 := by nlinarith only [a]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

/-- Arithmetic data only. The number of colours times the degree is the exact
square of the real scale. -/
structure Sampling (d n M : ℕ) : Prop where
  big : 64 ≤ d
  wide : (1024*col)^4 ≤ d
  banded : band (scale d) (col*n)
  scaleLower : scale d ≤ 5*M
  scaleUpper : M ≤ 4*scale d
  large : threshold ≤ M
  lowerSquare : M*M ≤ col*n
  upperSquare : col*n ≤ M*M+2*M
  root : rt M ^ 2 = (col:ℝ)*n
  near : |(scale d:ℝ) - rt M/Saddle.alpha| ≤ col+1

theorem Sampling.col_le {d n M : ℕ} (S : Sampling d n M) : col ≤ 2^(d/40) :=
  (Nat.lt_two_pow_self (n:=col)).le.trans
    (Nat.pow_le_pow_right (by decide) (by have := col_wide S.wide; omega))

theorem col_small {d : ℕ} (h : 4096*col ≤ d) : col^4 ≤ 2^d := by
  have a := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=col)).le 4
  rw [← pow_mul] at a
  exact a.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Sampling.rt_upper {d n M : ℕ} (S : Sampling d n M) : rt M ≤ 4*(scale d:ℝ) := by
  have b : (col:ℝ)*n ≤ 8*(scale d:ℝ)^2 := by exact_mod_cast S.banded.2
  rw [← S.root] at b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [b,sq_nonneg (scale d:ℝ)]

theorem Sampling.rt_lower {d n M : ℕ} (S : Sampling d n M) : (scale d:ℝ) ≤ 5*rt M := by
  have a : (scale d:ℝ) ≤ 5*M := by exact_mod_cast S.scaleLower
  linarith only [a,rt_low M]

def factor (d : ℕ) : ℝ := 81+48*(d:ℝ)

/-- The geometric mean of the first cycle lengths, all colours together. -/
def colMean (L j : ℕ) : ℝ := ∑ k ∈ Finset.range j, center (col*(((k:ℝ)+1)/L))

theorem colMean_nonneg {L : ℕ} (h : 0 < L) (j : ℕ) : 0 ≤ colMean L j :=
  Finset.sum_nonneg fun i _ => (center_bounds (mul_pos (by exact_mod_cast col_pos)
    (by positivity))).1

theorem colMean_le {L : ℕ} (h : 0 < L) (j : ℕ) : colMean L j ≤ j := by
  unfold colMean
  apply le_trans (b:=∑ _ ∈ Finset.range j, (1:ℝ))
  · exact Finset.sum_le_sum (fun i _ => (center_bounds (mul_pos (by exact_mod_cast col_pos)
      (by positivity))).2)
  simp

structure Estimates (d : ℕ) (f : ℕ → ℕ) : Prop where
  wide : (1024*col)^4 ≤ d
  whole : col ∣ scale d
  cap : ∀ k : ℕ, (k:ℝ)*f k ≤ (scale d:ℝ)*(1+factor d)
  absent : ∀ k : ℕ, (scale d:ℝ)*(1+factor d)<k → f k = 0
  exactCenter : ∀ j : ℕ, 0 < j → j ≤ width d →
    |(weight j f : ℝ) - scale d*colMean (scale d) j| ≤
      (scale d:ℝ)*√(j:ℝ)*factor d
  angular : ∀ (z : Chord.Circle) (s : ℕ), 2^d ≤ s → col*s ≤ scale d →
    amp*scale d*(level s z.val)^2 ≤ 131072 *
      ∑ k ∈ Finset.Ico (2*s) (4*s), (f k:ℝ)*(D z.val k)^2

end Contour.Tilt
