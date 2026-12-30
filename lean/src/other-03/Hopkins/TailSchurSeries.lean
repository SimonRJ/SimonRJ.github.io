import Hopkins.Gegen
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# A one-row alternant identity by a formal generating series

Replacing the constant column of a Vandermonde by geometric series in
reciprocal nodes gives the product of those series times the original
determinant. No division by differences of nodes is used.
-/
noncomputable section
namespace Hopkins
open Finset Matrix PowerSeries

def tailGeo (x : ℂ) : PowerSeries ℂ := PowerSeries.mk (fun m => x^m)

theorem tail_geo_cancel (x : ℂ) :
    (1 - X * C ℂ x) * tailGeo x = 1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero =>
    rw [map_sub,tailGeo,coeff_mk,pow_zero,coeff_one,if_pos rfl,coeff_zero_eq_constantCoeff,
      map_mul,constantCoeff_X,zero_mul,sub_zero]
  | succ n =>
    rw [map_sub,coeff_succ_X_mul,coeff_C_mul,tailGeo,coeff_mk,coeff_mk,
      coeff_one,if_neg (Nat.succ_ne_zero _),pow_succ',sub_self]

private def monicShift (j : ℕ) : Polynomial (PowerSeries ℂ) :=
  match j with
  | 0 => 1
  | k+1 => Polynomial.X^k * (Polynomial.X - Polynomial.C X)

private theorem monicShift_degree (j : ℕ) : (monicShift j).natDegree = j := by
  cases j with
  | zero => simp [monicShift]
  | succ n =>
    rw [monicShift,(Polynomial.monic_X_pow _).natDegree_mul
      (Polynomial.monic_X_sub_C _),Polynomial.natDegree_X_pow,Polynomial.natDegree_X_sub_C]

private theorem monicShift_monic (j : ℕ) : (monicShift j).Monic := by
  cases j with
  | zero => exact Polynomial.monic_one
  | succ n => exact (Polynomial.monic_X_pow _).mul (Polynomial.monic_X_sub_C _)

variable {d : ℕ}

def oneRowSchur (x : Fin d → ℂ) (k : ℕ) : ℂ :=
  coeff ℂ k (∏ i, tailGeo (x i))

private def geoDet (w : Fin d → ℂˣ) : Matrix (Fin d) (Fin d) (PowerSeries ℂ) :=
  Matrix.of fun i j => if j.val = 0 then tailGeo (w i : ℂ)⁻¹
    else C ℂ ((w i : ℂ)^j.val)

private theorem times_geoDet (w : Fin d → ℂˣ) :
    (∏ i, (1 - X * C ℂ (w i : ℂ)⁻¹)) * (geoDet w).det =
      C ℂ (Matrix.vandermonde (fun i => (w i : ℂ))).det := by
  let v (i : Fin d) := C ℂ (w i : ℂ)
  have hmap : (C ℂ).mapMatrix (Matrix.vandermonde (fun i => (w i : ℂ))) =
      Matrix.vandermonde v := by
    ext i j
    simp [RingHom.mapMatrix_apply,v,Matrix.vandermonde_apply]
  rw [← Matrix.det_mul_column, RingHom.map_det,hmap,
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun j => monicShift j.val)
      (fun j => monicShift_degree _) (fun j => monicShift_monic _)]
  congr 1
  ext i j
  simp only [Matrix.of_apply,geoDet]
  cases h : j.val with
  | zero => rw [if_pos rfl,tail_geo_cancel,monicShift,Polynomial.eval_one]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero _),monicShift,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X,Polynomial.eval_C, map_pow, pow_succ]
    have hmul : C ℂ (w i : ℂ)⁻¹ * C ℂ (w i : ℂ) = 1 := by
      rw [← map_mul,inv_mul_cancel₀ (Units.ne_zero _),map_one]
    unfold v
    rw [sub_mul,one_mul,mul_assoc,mul_left_comm (C ℂ (w i : ℂ)⁻¹),hmul,mul_one]
    ring

private theorem geoDet_value (w : Fin d → ℂˣ) :
    (geoDet w).det = (∏ i, tailGeo (w i : ℂ)⁻¹) *
      C ℂ (Matrix.vandermonde (fun i => (w i : ℂ))).det := by
  rw [← times_geoDet, ← mul_assoc, ← prod_mul_distrib]
  simp only [mul_comm (tailGeo _) _,tail_geo_cancel,prod_const_one,one_mul]

theorem one_row_alternant {n : ℕ} (w : Fin (n+1) → ℂˣ) (k : ℕ) :
    (∑ σ : Equiv.Perm (Fin (n+1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (w (σ 0) : ℂ)⁻¹ ^ k * ∏ j, (w (σ j) : ℂ)^j.val) =
      oneRowSchur (fun i => (w i : ℂ)⁻¹) k * (vandermonde (fun i => (w i : ℂ))).det := by
  have h := congrArg (coeff ℂ k) (geoDet_value w)
  rw [coeff_mul_C,det_apply',map_sum] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [geoDet,of_apply,Fin.val_zero,Fin.val_succ,if_pos rfl,Nat.succ_ne_zero,
    ↓reduceIte,pow_zero,one_mul]
  rw [← map_prod, ← map_intCast (C ℂ), coeff_C_mul, coeff_mul_C,tailGeo,coeff_mk,mul_assoc]

end Hopkins
