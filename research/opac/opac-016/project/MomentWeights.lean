import MomentBase
import Mathlib.Tactic.LinearCombination

/-! Bounds for the monomials in the two relative standard deviations.
The variables a and b here are the square roots of x and y in Section 7. -/
namespace RawMoments
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Shares (a b : F) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  unit : a^2+b^2 = 1
  c3 : a^3+b^3 ≤ 1
  c4 : a^4+b^4+2*a^2*b^2 = 1
  c5 : a^5+b^5+2*a^2*b^2 ≤ 1
  c6 : a^6+b^6+3*a^2*b^2 = 1
  c7 : a^7+b^7+3*a^2*b^2 ≤ 1
  c8 : a^8+b^8+4*(a^6*b^2+a^2*b^6)+6*a^4*b^4 = 1
  d5 : a^3*b^2+a^2*b^3 ≤ 2*a^2*b^2
  d6 : a^4*b^2+a^2*b^4 = a^2*b^2
  odd6 : a^3*b^3 ≤ a^2*b^2
  d7 : a^5*b^2+a^2*b^5 ≤ a^2*b^2
  odd7 : a^3*b^4+a^4*b^3 ≤ a^2*b^2
  odd8 : a^5*b^3+a^3*b^5 ≤ a^6*b^2+a^2*b^6+2*a^4*b^4

theorem shares {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a^2+b^2 = 1) : Shares a b := by
  have h : a ≤ 1 := by nlinarith only [sq_nonneg (a-1),sq_nonneg b,e]
  have k : b ≤ 1 := by nlinarith only [sq_nonneg (b-1),sq_nonneg a,e]
  have u : a^3 ≤ a^2 := pow_le_pow_of_le_one ha h (by decide)
  have v : b^3 ≤ b^2 := pow_le_pow_of_le_one hb k (by decide)
  have s : a^3+b^3 ≤ 1 := (add_le_add u v).trans_eq e
  have t : a^2*b^2*(a^2+b^2) = a^2*b^2 := by rw [e,mul_one]
  have l4 : a^4+b^4+2*a^2*b^2 = 1 := by
    linear_combination (a^2+b^2+1)*e
  have l6 : a^6+b^6+3*a^2*b^2 = 1 := by
    linear_combination (a^4 + 2*a^2*b^2 + b^4 + a^2 + b^2 + 1)*e - 3*t
  have l8 : a^8+b^8+4*(a^6*b^2+a^2*b^6)+6*a^4*b^4 = 1 := by
    calc
      _ = (a^2+b^2)^4 := by ring
      _ = _ := by rw [e,one_pow]
  have o6 : a^3*b^3 ≤ a^2*b^2 :=
    mul_le_mul u v (pow_nonneg hb _) (sq_nonneg a)
  refine ⟨ha,hb,e,s,l4,?_,l6,?_,l8,?_,?_,o6,?_,?_,?_⟩
  · exact (add_le_add (add_le_add
      (pow_le_pow_of_le_one ha h (show 4 ≤ 5 by decide))
      (pow_le_pow_of_le_one hb k (show 4 ≤ 5 by decide))) le_rfl).trans_eq l4
  · exact (add_le_add (add_le_add
      (pow_le_pow_of_le_one ha h (show 6 ≤ 7 by decide))
      (pow_le_pow_of_le_one hb k (show 6 ≤ 7 by decide))) le_rfl).trans_eq l6
  · linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg b),
      mul_le_mul_of_nonneg_left v (sq_nonneg a)]
  · linarith only [t]
  · linarith only [mul_le_mul_of_nonneg_left s (show 0 ≤ a^2*b^2 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_right u (show 0 ≤ b^4 by positivity),
      mul_le_mul_of_nonneg_left v (show 0 ≤ a^4 by positivity),t]
  · calc
      _ = a^3*b^3*(a^2+b^2) := by ring
      _ ≤ a^2*b^2*(a^2+b^2)^2 := by rw [e,one_pow,mul_one,mul_one]; exact o6
      _ = _ := by ring

#print axioms shares
end RawMoments
