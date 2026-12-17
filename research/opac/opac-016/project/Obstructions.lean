import Localize
import Uniform

namespace MinimalObstruction

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Bounds for the reciprocal ratio of the formal positive-cost model. -/
theorem model (a b c e j s : α)
    (lower : a ≤ c) (upper : c ≤ s*a)
    (el : 0 ≤ e) (eu : e ≤ s*b) (rec : (j+1)*b+e = c) :
    a ≤ (j+1+s)*b ∧ (j+1)*b ≤ s*a := by
  constructor <;> linarith

/-- The transfer from both relative estimates to the actual hook ratio. -/
theorem tail (r s j a b x y : α)
    (hr : 0 < r) (hs : 0 < s) (hj : 0 ≤ j)
    (ha : 0 < a) (hb : 0 < b)
    (hl : a ≤ (j+1+s)*b) (hu : (j+1)*b ≤ s*a)
    (xlo : 9*a ≤ 10*x) (xhi : 10*x ≤ 11*a)
    (ylo : 9*b ≤ 10*y) (yhi : 10*y ≤ 11*b) :
    (j+1)/(2*r*s) ≤ x/(r*y) ∧ x/(r*y) ≤ 2*(j+1+s)/r := by
  have yp : 0 < y := by linarith
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have q : (j+1)*y ≤ 2*s*x := by
      have h1 := mul_le_mul_of_nonneg_left yhi (show 0 ≤ j+1 by linarith)
      have h2 := mul_le_mul_of_nonneg_left xlo hs.le
      linarith only [h1,h2,hu,mul_pos hs ha]
    linarith only [mul_le_mul_of_nonneg_left q hr.le]
  · apply (div_le_div_iff₀ (by positivity) hr).2
    have q : x ≤ 2*(j+1+s)*y := by
      have h1 := mul_le_mul_of_nonneg_left ylo (show 0 ≤ j+1+s by linarith)
      linarith only [hl,h1,xhi,ha]
    linarith only [mul_le_mul_of_nonneg_left q hr.le]

theorem bridge (r s k j : α) (hr : 0 < r) (hs : 0 < s) (hj : j+1 ≤ k)
    (hk : 0 < k) :
    2*(j+1+s)/r < (8*s*(k+s)+1)/(2*r*s) := by
  apply (div_lt_div_iff₀ hr (by positivity)).2
  have q := mul_le_mul_of_nonneg_left hj (show 0 ≤ r*s by positivity)
  linarith only [q,mul_pos (mul_pos hr hs) hk,mul_pos hr (sq_pos_of_pos hs),hr]

/-- v is twelve times the variance of the complementary row. -/
theorem variance (d c e v : α) (hd : 100 ≤ d) (hc : 1000*c ≤ d)
    (he : 100*e ≤ d) (ec : 0 ≤ e)
    (left : (4/5)*((d-2*c+1)^2-1) ≤ v)
    (right : v ≤ (3/4+9/320+1/256)*d^2+3*e^2) : False := by
  have a : (998/1000*d)^2 ≤ (d-2*c+1)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have b : (100*e)^2 ≤ d^2 := pow_le_pow_left₀ (by linarith) he _
  have u : 100^2 ≤ d^2 := pow_le_pow_left₀ (by norm_num) hd _
  linarith only [a,b,u,left,right]

theorem weight (D E N t : ℕ) (hd : 100 ≤ D) (he : 100*E ≤ D)
    (n : N ≤ 2*D^2+E) (five : 2*t ≤ N+1) : N+5*t < 12*D^2 := by
  have p : D ≤ D^2 := by nlinarith
  omega

#print axioms model
#print axioms tail
#print axioms bridge
#print axioms variance
#print axioms weight
end MinimalObstruction
