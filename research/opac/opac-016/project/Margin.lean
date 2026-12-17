import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Effective
/-- Transfer a positive curvature margin through errors in three factors.
The estimate is uniform over linearly ordered commutative rings, including
the real numbers. -/
theorem product_error {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] (a b x y B e : α) (ha : |a| ≤ B) (hy : |y| ≤ B)
    (hx : |a-x| ≤ e) (hb : |b-y| ≤ e) :
    |a*b-x*y| ≤ 2*B*e := by
  have nn : 0 ≤ e := (abs_nonneg _).trans hx
  have nb : 0 ≤ B := (abs_nonneg _).trans ha
  have prod : ∀ i j : α, |i| ≤ B → |j| ≤ e → |i*j| ≤ B*e := by
    intro i j hi hj
    obtain ⟨l,r⟩ := abs_le.mp hi
    obtain ⟨t,u⟩ := abs_le.mp hj
    rw [abs_le]
    rcases le_total 0 j with h|h
    · constructor
      · have v := mul_le_mul_of_nonneg_right l h
        linarith only [v,mul_le_mul_of_nonneg_left u nb]
      · exact mul_le_mul r u h nb
    · constructor
      · have v := mul_le_mul_of_nonpos_right r h
        linarith only [v,mul_le_mul_of_nonneg_left t nb]
      · have v := mul_le_mul_of_nonpos_right l h
        linarith only [v,mul_le_mul_of_nonneg_left t nb]
  have p := abs_le.mp (prod a (b-y) ha hb)
  have q := abs_le.mp (prod y (a-x) hy hx)
  rw [abs_le]
  constructor <;> linarith

theorem transfer {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] (p d q l a b c B e : α)
    (h1 : |a| ≤ B) (h2 : |d| ≤ B) (h3 : |l| ≤ B) (h4 : |q| ≤ B)
    (e1 : |a-d| ≤ e) (e2 : |b-d| ≤ e)
    (e3 : |l-p| ≤ e) (e4 : |c-q| ≤ e)
    (margin : 4*B*e < d*d-p*q) : 0 < a*b-l*c := by
  have t := abs_le.mp (product_error a b d d B e h1 h2 e1 e2)
  have u := abs_le.mp (product_error l c p q B e h3 h4 e3 e4)
  linarith

/-- If the dominant multiplicity stays below the indicated cap and
five-cycles cannot be removed by width, the reduced weight is bounded. -/
theorem size_bound (M cap t n : ℕ) (hc : M ≤ cap) (hw : 2*t ≤ M+1)
    (hn : n=M+5*t) (h : 1 ≤ cap) : n ≤ 6*cap := by omega
#print axioms transfer
#print axioms size_bound

theorem threshold {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (H S e : α) (big : 2 ≤ H) (cut : H^40 ≤ S)
    (error : S * e^2 ≤ H^14) :
    H^3*(4*(2*H^2)*e) < 1 := by
  have hp : 0 < H := lt_of_lt_of_le (by norm_num) big
  have h16 : (64:α) < H^16 := by
    have t := pow_le_pow_left₀ (by norm_num : (0:α) ≤ 2) big 16
    norm_num at t
    linarith only [t]
  have q := (mul_le_mul_of_nonneg_right cut (sq_nonneg e)).trans error
  have u := mul_le_mul_of_nonneg_left q (show 0 ≤ (64:α)*H^10 by positivity)
  have v := mul_lt_mul_of_pos_right h16 (show 0 < H^24 by positivity)
  have a : H^40 * (H^3*(4*(2*H^2)*e))^2 < H^40 * 1 := by
    linarith only [u,v]
  have b := lt_of_mul_lt_mul_left a (show 0 ≤ H^40 by positivity)
  nlinarith only [b]
#print axioms threshold
end Effective
