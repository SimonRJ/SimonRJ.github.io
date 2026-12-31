import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The offset coefficients for clusters of size two and six

All identities hold over a commutative ring. We use the finite Cauchy product in each
degree. In particular, the arguments require no convergence and no division by the
difference of the two roots. The coefficient of degree two in the Taylor expansion of
a polynomial, multiplied by two, represents its second formal derivative.
-/

namespace Hopkins

open Finset

variable {R : Type*} [CommRing R]

/-- Coefficient of the product of two ordinary generating series. -/
def cauchyCoeff (f g : ℕ → R) (n : ℕ) : R :=
  ∑ p ∈ antidiagonal n, f p.1 * g p.2

/-- Complete homogeneous coefficient in two variables, one copy of each. -/
def twoCoeff (a b : R) : ℕ → R :=
  cauchyCoeff (a ^ ·) (b ^ ·)

/-- Complete homogeneous coefficient in six variables, three copies of each. -/
def sixCoeff (a b : R) : ℕ → R :=
  cauchyCoeff (twoCoeff a b) (cauchyCoeff (twoCoeff a b) (twoCoeff a b))

/-- Second-kind Chebyshev sequence. -/
def chebU (x : R) : ℕ → R
  | 0 => 1
  | 1 => 2*x
  | n+2 => 2*x*chebU x (n+1) - chebU x n

/-- First-kind Chebyshev sequence. -/
def chebT (x : R) : ℕ → R
  | 0 => 1
  | 1 => x
  | n+2 => 2*x*chebT x (n+1) - chebT x n

/-- Coefficient of degree `n` in the cube of the generating series for `chebU x`. -/
def chebCube (x : R) : ℕ → R :=
  cauchyCoeff (chebU x) (cauchyCoeff (chebU x) (chebU x))

@[simp] theorem cauchyCoeff_zero (f g : ℕ → R) :
    cauchyCoeff f g 0 = f 0 * g 0 := by
  simp [cauchyCoeff]

theorem cauchyCoeff_one (f g : ℕ → R) :
    cauchyCoeff f g 1 = f 0 * g 1 + f 1 * g 0 := by
  unfold cauchyCoeff
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp

theorem twoCoeff_succ (a b : R) (n : ℕ) :
    twoCoeff a b (n + 1) = b ^ (n + 1) + a * twoCoeff a b n := by
  unfold twoCoeff cauchyCoeff
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp only [pow_zero, one_mul, pow_succ', mul_assoc, mul_sum]

theorem twoCoeff_eq_chebU {a b x : R} (hs : a + b = 2*x) (hp : a*b = 1) (n : ℕ) :
    twoCoeff a b n = chebU x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU, twoCoeff]
  | one => simp [chebU, twoCoeff, cauchyCoeff_one, ← hs, add_comm]
  | more n ih ih' =>
    rw [chebU, ← ih, ← ih', ← hs, twoCoeff_succ a b (n+1), pow_succ, twoCoeff_succ a b n]
    linear_combination -(twoCoeff a b n) * hp

theorem sixCoeff_eq_chebCube {a b x : R} (hs : a + b = 2*x) (hp : a*b = 1) :
    sixCoeff a b = chebCube x := by
  unfold sixCoeff chebCube
  rw [funext (twoCoeff_eq_chebU hs hp)]

/-- Multiplication by `1 - 2*x*t + t²` removes one factor from a Cauchy product. -/
theorem cauchyChebU_rec (x : R) (f : ℕ → R) (n : ℕ) :
    cauchyCoeff (chebU x) f (n + 2) =
      f (n + 2) + 2*x*cauchyCoeff (chebU x) f (n + 1) - cauchyCoeff (chebU x) f n := by
  unfold cauchyCoeff
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ]
  simp only [chebU, one_mul, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  ring

/-- The first variation of `chebU`, with the degree shift arising from the factor `t`. -/
def chebDU (x : R) : ℕ → R
  | 0 => 0
  | n+1 => 2 * cauchyCoeff (chebU x) (chebU x) n

/-- The second variation of `chebU`, including the factor `8*t²`. -/
def chebDDU (x : R) : ℕ → R
  | 0 => 0
  | 1 => 0
  | n+2 => 8 * chebCube x n

theorem chebDU_rec (x : R) (n : ℕ) :
    chebDU x (n+2) = 2*chebU x (n+1) + 2*x*chebDU x (n+1) - chebDU x n := by
  cases n with
  | zero => simp [chebDU, cauchyCoeff_one, chebU]; ring
  | succ n =>
    simp only [Nat.succ_eq_add_one, chebDU]
    rw [cauchyChebU_rec]
    ring

theorem chebDDU_rec (x : R) (n : ℕ) :
    chebDDU x (n+2) = 4*chebDU x (n+1) + 2*x*chebDDU x (n+1) - chebDDU x n := by
  match n with
  | 0 => simp [chebDDU, chebDU, chebCube, chebU]; ring
  | 1 => simp [chebDDU, chebDU, chebCube, cauchyCoeff_one, chebU]; ring
  | k+2 =>
    simp only [chebDDU, chebCube, chebDU]
    rw [cauchyChebU_rec]
    ring

open Polynomial in
/-- Taylor coefficients give the two formal derivatives, including over rings of
positive characteristic. No cancellation of the factor two is used. -/
theorem chebU_taylor (x : R) (n : ℕ) :
    (chebU (C x + X) n).coeff 0 = chebU x n ∧
    (chebU (C x + X) n).coeff 1 = chebDU x n ∧
    2 * (chebU (C x + X) n).coeff 2 = chebDDU x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU, chebDU, chebDDU, coeff_one]
  | one => simp [chebU, chebDU, chebDDU, coeff_X, coeff_C, coeff_ofNat_mul]
  | more n ih ih' =>
    rw [chebU, chebU.eq_3 x n, chebDU_rec, chebDDU_rec]
    simp only [mul_assoc, add_mul, coeff_sub, coeff_ofNat_mul, coeff_add, coeff_C_mul,
      coeff_X_mul_zero, coeff_X_mul, ih.1, ih'.1, ih.2.1, ih'.2.1, ← ih.2.2, ← ih'.2.2]
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem chebT_succ (x : R) (n : ℕ) :
    chebT x (n+1) = chebU x (n+1) - x*chebU x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT, chebU]; ring
  | one => simp [chebT, chebU]; ring
  | more n ih ih' =>
    rw [chebT, ih', ih, chebU.eq_3 x (n+1), chebU.eq_3 x n]
    ring

theorem chebDU_closed (x : R) (n : ℕ) :
    (1 - x ^ 2) * chebDU x n = x * chebU x n - (n + 1 : R) * chebT x (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU, chebT, chebDU]
  | one => simp [chebU, chebT, chebDU]; ring
  | more n ih ih' =>
    rw [chebDU_rec, chebU, chebT]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, chebT_succ, chebU.eq_3] at ih ih' ⊢
    linear_combination 2*x*ih' - ih

/-- The second-kind Chebyshev differential equation, with the degree term written
using the offset plus one. -/
theorem chebU_ode (x : R) (n : ℕ) :
    (1 - x ^ 2) * chebDDU x n =
      3*x*chebDU x n - ((n + 1 : R)^2 - 1) * chebU x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU, chebDU, chebDDU]
  | one => simp [chebU, chebDU, chebDDU]; ring
  | more n ih ih' =>
    have h := chebDU_closed x (n+1)
    rw [chebT_succ, chebU] at h
    rw [chebDDU_rec, chebDU_rec, chebU]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at ih' h ⊢
    linear_combination 2*x*ih' - ih + 4*h

theorem chebDDU_closed (x : R) (n : ℕ) :
    (1 - x ^ 2) ^ 2 * chebDDU x n =
      -((n + 1 : R) ^ 2 * (1 - x ^ 2) - 1 - 2 * x ^ 2) * chebU x n -
        3 * (n + 1 : R) * x * chebT x (n+1) := by
  linear_combination (1 - x^2)*chebU_ode x n + 3*x*chebDU_closed x n

/-- Exact relation between the shift by one in a pair and the shift by three in a
triple pair. -/
theorem chebCube_shift (x : R) (L : ℕ) (hL : 3 ≤ L) :
    8 * chebCube x (L - 3) = chebDDU x (L - 1) := by
  conv_rhs => rw [show L - 1 = L - 3 + 2 by omega, chebDDU]

open Polynomial in
theorem chebCube_taylor (x : R) (L : ℕ) (hL : 3 ≤ L) :
    8 * chebCube x (L - 3) = 2 * (chebU (C x + X) (L - 1)).coeff 2 :=
  (chebCube_shift x L hL).trans (chebU_taylor x (L - 1)).2.2.symm

/-- Formula for the cubic coefficient in terms of the two Chebyshev sequences.
The polynomial form includes the two endpoints `x = ±1`. -/
theorem chebCube_closed (x : R) (L : ℕ) (hL : 3 ≤ L) :
    (1 - x ^ 2) ^ 2 * (8 * chebCube x (L - 3)) =
      -((L : R) ^ 2 * (1 - x ^ 2) - 1 - 2 * x ^ 2) * chebU x (L - 1) -
        3 * (L : R) * x * chebT x L := by
  rw [chebCube_shift x L hL, chebDDU_closed, ← Nat.cast_succ,
    show (L - 1).succ = L by omega, show L - 1 + 1 = L by omega]

/-- The coefficient identity for explicit reciprocal variables. -/
theorem sixCoeff_closed {a b x : R} (hs : a + b = 2*x) (hp : a*b = 1)
    (L : ℕ) (hL : 3 ≤ L) :
    (1 - x ^ 2) ^ 2 * (8 * sixCoeff a b (L - 3)) =
      -((L : R) ^ 2 * (1 - x ^ 2) - 1 - 2 * x ^ 2) * twoCoeff a b (L - 1) -
        3 * (L : R) * x * chebT x L := by
  rw [sixCoeff_eq_chebCube hs hp, twoCoeff_eq_chebU hs hp, chebCube_closed x L hL]

variable {S : Type*} [CommRing S]

/-- The Chebyshev recurrence is preserved by scalar extension. -/
theorem map_chebU (φ : R →+* S) (x : R) (n : ℕ) :
    φ (chebU x n) = chebU (φ x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU]
  | one => simp [chebU, map_ofNat]
  | more n ih ih' =>
    rw [chebU, chebU.eq_3 (φ x) n, map_sub, map_mul, map_mul, map_ofNat, ih, ih']

/-- The degree-wise cubic convolution commutes with scalar extension. -/
theorem map_chebCube (φ : R →+* S) (x : R) (n : ℕ) :
    φ (chebCube x n) = chebCube (φ x) n := by
  simp only [chebCube, cauchyCoeff, map_sum, map_mul, map_chebU]

end Hopkins
