import SignLaws.FixCoefficient
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The sum over the beads as a coefficient

The weighted sum of the powers of the beads is a coefficient of a rational function at infinity.
Hence it is a polynomial in the power sums of the beads.
-/
noncomputable section
open Finset PowerSeries
namespace SignLaws.Fix
open SignLaws.Long
open scoped Nat

/-- The linear factor `1 - a X`. -/
def lin (a : ℚ) : ℚ⟦X⟧ := 1 - C ℚ a * X

theorem lin_const (a : ℚ) : constantCoeff ℚ (lin a) = 1 := by simp [lin]

/-- The logarithmic derivative, multiplied by `X`. -/
def LD (f s : ℚ⟦X⟧) : Prop := X * d⁄dX ℚ f = s * f

theorem LD.mul {f g s t : ℚ⟦X⟧} (hf : LD f s) (hg : LD g t) : LD (f*g) (s+t) := by
  unfold LD at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination g*hf + f*hg

theorem LD.one : LD 1 0 := by unfold LD; simp

theorem LD.prod {ι : Type*} (u : Finset ι) (f s : ι → ℚ⟦X⟧) (h : ∀ i ∈ u, LD (f i) (s i)) :
    LD (∏ i ∈ u, f i) (∑ i ∈ u, s i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using LD.one
  | insert _ _ hn ih =>
    rw [prod_insert hn,sum_insert hn]
    exact (h _ (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem LD.inv {f s : ℚ⟦X⟧} (hf : LD f s) (h : constantCoeff ℚ f ≠ 0) : LD f⁻¹ (-s) := by
  unfold LD at *
  have e : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel _ h
  have d := congrArg (d⁄dX ℚ) e
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at d
  have : X * d⁄dX ℚ f⁻¹ = f⁻¹*(f*(X * d⁄dX ℚ f⁻¹)) := by rw [← mul_assoc,mul_comm f⁻¹ f,e,one_mul]
  rw [this]
  have k : f*(X * d⁄dX ℚ f⁻¹) = -(f⁻¹*(X * d⁄dX ℚ f)) := by linear_combination X*d
  rw [k,hf]
  linear_combination (-s*f⁻¹)*e

/-- The power sums `a X + a² X² + ...`. -/
def geo (a : ℚ) : ℚ⟦X⟧ := PowerSeries.mk fun m => if m = 0 then 0 else a^m

theorem lin_LD (a : ℚ) : LD (lin a) (-geo a) := by
  unfold LD lin
  have h : geo a * (1 - C ℚ a * X) = C ℚ a * X := by
    ext n
    rw [mul_sub,mul_one,map_sub,show geo a * (C ℚ a * X) = C ℚ a * (geo a * X) by ring,coeff_C_mul,coeff_C_mul]
    cases n with
    | zero => simp [geo]
    | succ n =>
      rw [coeff_succ_mul_X,coeff_X]
      simp only [geo,coeff_mk,Nat.add_eq_zero,one_ne_zero,and_false,if_false]
      by_cases e : n = 0
      · subst e; simp
      · rw [if_neg e,if_neg (by omega)]; ring
  have d : d⁄dX ℚ (1 - C ℚ a * X) = -C ℚ a := by
    rw [map_sub,Derivation.map_one_eq_zero,Derivation.leibniz]
    simp
  rw [d,neg_mul,h]; ring

/-- The recursion for the coefficients. -/
theorem LD.coeff {f s : ℚ⟦X⟧} (h : LD f s) (s0 : constantCoeff ℚ s = 0) (n : ℕ) :
    ((n:ℚ)+1)*PowerSeries.coeff ℚ (n+1) f =
      ∑ i ∈ range (n+1), PowerSeries.coeff ℚ (i+1) s * PowerSeries.coeff ℚ (n-i) f := by
  have e := congrArg (PowerSeries.coeff ℚ (n+1)) h
  rw [mul_comm X,coeff_succ_mul_X,coeff_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ'] at e
  rw [← coeff_zero_eq_constantCoeff_apply] at s0
  rw [s0,zero_mul,add_zero] at e
  rw [mul_comm,e]
  exact sum_congr rfl fun i _ => by rw [show n+1-(i+1) = n-i by omega]

/-! ### Partial fractions -/

theorem partial_fractions {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℚ)
    (inj : Function.Injective x) (x0 : ∀ i, x i ≠ 0) (M : Polynomial ℚ) (k : ℕ)
    (hM : M.natDegree ≤ k + Fintype.card ι) (n : ℕ) (hn : k < n) :
    PowerSeries.coeff ℚ n ((M:ℚ⟦X⟧) * (∏ i, lin (x i))⁻¹) =
      ∑ i, M.eval (x i)⁻¹ / (∏ j ∈ univ.erase i, (1 - x j/x i)) * (x i)^n := by
  set f : ι → Polynomial ℚ := fun i => 1 - Polynomial.C (x i) * Polynomial.X
  have fl (i : ι) : ((f i : Polynomial ℚ) : ℚ⟦X⟧) = lin (x i) := by
    unfold f lin
    rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
  set Dp := ∏ i, f i
  have fd (i : ι) : (f i).natDegree = 1 := by
    have : f i = Polynomial.C (-x i) * Polynomial.X + Polynomial.C 1 := by
      unfold f; rw [Polynomial.C_neg,Polynomial.C_1]; ring
    rw [this]; exact Polynomial.natDegree_linear (neg_ne_zero.mpr (x0 i))
  have fn (i : ι) : f i ≠ 0 := by intro h; have := fd i; rw [h] at this; simp at this
  have Dn : Dp ≠ 0 := prod_ne_zero_iff.mpr fun i _ => fn i
  have Dd : Dp.natDegree = Fintype.card ι := by
    unfold Dp
    rw [Polynomial.natDegree_prod _ _ fun i _ => fn i]
    simp [fd]
  have Dc : ((Dp : Polynomial ℚ) : ℚ⟦X⟧) = ∏ i, lin (x i) := by
    unfold Dp
    rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_prod]
    exact prod_congr rfl fun i _ => by rw [Polynomial.coeToPowerSeries.ringHom_apply,fl]
  have D0 : constantCoeff ℚ (∏ i, lin (x i)) ≠ 0 := by
    rw [map_prod]; simp [lin_const]
  set P := M / Dp
  set Rm := M % Dp
  have split : M = Dp * P + Rm := (EuclideanDomain.div_add_mod M Dp).symm
  have Pd : P.natDegree ≤ k := by
    by_cases h : Dp.degree ≤ M.degree
    · have a := Polynomial.degree_add_div Dn h
      by_cases P0 : P = 0
      · rw [P0]; simp
      · have M0 : M ≠ 0 := by
          rintro rfl
          rw [Polynomial.degree_zero,le_bot_iff,Polynomial.degree_eq_bot] at h
          exact Dn h
        rw [Polynomial.degree_eq_natDegree Dn,Polynomial.degree_eq_natDegree P0,
          Polynomial.degree_eq_natDegree M0] at a
        have : Dp.natDegree + P.natDegree = M.natDegree := by exact_mod_cast a
        omega
    · have : P = 0 := (Polynomial.div_eq_zero_iff Dn).mpr (not_le.mp h)
      rw [this]; simp
  have node : Function.Injective fun i => (x i)⁻¹ := fun i j h => inj (inv_injective h)
  have ev (i : ι) : Dp.eval (x i)⁻¹ = 0 := by
    unfold Dp
    rw [Polynomial.eval_prod]
    refine prod_eq_zero (mem_univ i) ?_
    unfold f; simp [x0 i]
  have RM (i : ι) : Rm.eval (x i)⁻¹ = M.eval (x i)⁻¹ := by
    conv_rhs => rw [split,Polynomial.eval_add,Polynomial.eval_mul,ev,zero_mul,zero_add]
  have int : Rm = ∑ i, Polynomial.C (M.eval (x i)⁻¹) * Lagrange.basis univ (fun i => (x i)⁻¹) i := by
    have := Lagrange.eq_interpolate (s:=univ) (v:=fun i => (x i)⁻¹) (f:=Rm) (node.injOn) (by
      have := EuclideanDomain.mod_lt M Dn
      have := Polynomial.degree_eq_natDegree Dn
      rw [card_univ,← Dd,← this]
      assumption)
    rw [Lagrange.interpolate_apply] at this
    simp only [RM] at this
    exact this
  have bas (i : ι) : Lagrange.basis univ (fun i => (x i)⁻¹) i =
      Polynomial.C (∏ j ∈ univ.erase i, (1 - x j/x i))⁻¹ * ∏ j ∈ univ.erase i, f j := by
    unfold Lagrange.basis
    rw [← prod_inv_distrib,map_prod,← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have ne := ne_of_mem_erase hj
    have xn : x i ≠ x j := fun h => ne (inj h).symm
    unfold Lagrange.basisDivisor f
    have a := x0 i
    have b := x0 j
    have c1 : (x i)⁻¹ - (x j)⁻¹ ≠ 0 := sub_ne_zero.mpr fun h => xn (inv_injective h)
    have c2 : 1 - x j/x i ≠ 0 := by
      rw [sub_ne_zero,ne_eq,eq_div_iff a,one_mul]; exact xn
    have e : ((x i)⁻¹-(x j)⁻¹)⁻¹ = -(x j)*(1-x j/x i)⁻¹ := by
      have : (x i)⁻¹-(x j)⁻¹ = -((x j)⁻¹*(1-x j/x i)) := by
        have q := inv_mul_cancel₀ b
        rw [div_eq_mul_inv]
        linear_combination (-(x i)⁻¹)*q
      rw [this,inv_neg,mul_inv,inv_inv]; ring
    rw [e,Polynomial.C_mul,Polynomial.C_neg]
    have : (Polynomial.C (x j) : Polynomial ℚ) * Polynomial.C (x j)⁻¹ = 1 := by
      rw [← Polynomial.C_mul,mul_inv_cancel₀ b,Polynomial.C_1]
    linear_combination Polynomial.C (1 - x j / x i)⁻¹*this
  have geom (i : ι) : (lin (x i))⁻¹ = PowerSeries.mk fun m => (x i)^m := by
    symm
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [lin_const]; exact one_ne_zero)]
    ext m
    unfold lin
    rw [mul_sub,mul_one,map_sub,show (PowerSeries.mk fun m => (x i)^m) * (C ℚ (x i) * X) =
      C ℚ (x i) * ((PowerSeries.mk fun m => (x i)^m) * X) by ring,coeff_C_mul]
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_mul_X,coeff_mk,coeff_mk,coeff_one,if_neg (by omega)]; ring
  have total : (M:ℚ⟦X⟧) * (∏ i, lin (x i))⁻¹ = (P:ℚ⟦X⟧) +
      ∑ i, C ℚ (M.eval (x i)⁻¹ / (∏ j ∈ univ.erase i, (1 - x j/x i))) * (lin (x i))⁻¹ := by
    have e : (M:ℚ⟦X⟧) = (∏ i, lin (x i)) * (P:ℚ⟦X⟧) +
        ∑ i, C ℚ (M.eval (x i)⁻¹ / (∏ j ∈ univ.erase i, (1 - x j/x i))) *
          ∏ j ∈ univ.erase i, lin (x j) := by
      conv_lhs => rw [split,Polynomial.coe_add,Polynomial.coe_mul,Dc,int]
      congr 1
      rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [bas,← mul_assoc,← Polynomial.C_mul,map_mul,map_prod,← div_eq_mul_inv]
      simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,fl]
    conv_lhs => rw [e]
    rw [add_mul,mul_right_comm,PowerSeries.mul_inv_cancel _ D0,one_mul,sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
    congr 1
    have D1 : constantCoeff ℚ (∏ j ∈ univ.erase i, lin (x j)) ≠ 0 := by
      rw [map_prod]; simp [lin_const]
    rw [← mul_prod_erase univ (fun i => lin (x i)) (mem_univ i),PowerSeries.mul_inv_rev,← mul_assoc,
      PowerSeries.mul_inv_cancel _ D1,one_mul]
  rw [total,map_add,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_add,map_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_C_mul,geom,coeff_mk]

end SignLaws.Fix
