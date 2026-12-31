import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-! # The algebra of one step of the recursion for the slope of the partition numbers -/
namespace SignLaws.Line

theorem shift_two {u x y : ℝ} (u0 : 0 < u) (y0 : 0 < y) (ux : u*x = 1) (m : x ≤ y)
    (sh : x^4*(1+u^4) = y^4) (u1 : u ≤ 1) :
    u^2*(1-u^4) ≤ 1/y^2 ∧ 1/y^2 ≤ u^2 ∧ u^3*(1-u^4) ≤ 1/y^3 := by
  have o : 1 ≤ u*y := by rw [← ux]; exact mul_le_mul_of_nonneg_left m u0.le
  have e4 : (u*y)^4 = 1 + u^4 := by
    have t : (u*x)^4 = 1 := by rw [ux,one_pow]
    calc (u*y)^4 = u^4*(x^4*(1+u^4)) := by rw [sh]; ring
      _ = (u*x)^4*(1+u^4) := by ring
      _ = _ := by rw [t,one_mul]
  have p4 : u^4 ≤ 1 := pow_le_one₀ u0.le u1
  have pr : (1+u^4)*(1-u^4) ≤ 1 := by
    have : (1+u^4)*(1-u^4) = 1-(u^4)^2 := by ring
    rw [this]; linarith [sq_nonneg (u^4)]
  have key (k : ℕ) (hk : k ≤ 4) : u^k*(1-u^4) ≤ 1/y^k := by
    rw [le_div_iff₀ (by positivity)]
    calc u^k*(1-u^4)*y^k = (u*y)^k*(1-u^4) := by ring
      _ ≤ (1+u^4)*(1-u^4) :=
        mul_le_mul_of_nonneg_right (by rw [← e4]; exact pow_le_pow_right₀ o hk) (by linarith)
      _ ≤ 1 := pr
  refine ⟨key 2 (by norm_num),?_,key 3 (by norm_num)⟩
  rw [div_le_iff₀ (by positivity),← mul_pow]
  exact one_le_pow₀ o

theorem frac_bounds {w : ℝ} (w0 : 0 < w) : w - w^2 ≤ w/(1+w) ∧ w/(1+w) ≤ w - w^2 + w^3 := by
  have w1 : 0 < 1+w := by linarith
  have c := pow_pos w0 3
  have d := pow_pos w0 4
  constructor
  · rw [le_div_iff₀ w1]; linarith [show (w-w^2)*(1+w) = w - w^3 by ring]
  · rw [div_le_iff₀ w1]; linarith [show (w-w^2+w^3)*(1+w) = w + w^4 by ring]

theorem square_mono {b w : ℝ} (h : b ≤ w) (s : w + b ≤ 1) : b - b^2 ≤ w - w^2 := by
  have := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr s)
  linarith [show (w-b)*(1-(w+b)) = (w-w^2)-(b-b^2) by ring]

/-- One step of the recursion preserves the two barriers. -/
theorem barrier_step {a A K u w w' s t : ℝ} (a0 : 0 < a) (K0 : 0 < K) (u0 : 0 < u) (u1 : u ≤ 1)
    (A1 : 4*K+1+8*a^2 ≤ A) (Au : A*u ≤ a) (xx : 4*a*u ≤ 1) (xx' : 4*u ≤ a) (w0 : 0 < w)
    (lo : w/(1+w) + a^2*u^4 - K*w*u^3 ≤ w') (up : w' ≤ w/(1+w) + a^2*u^4 + K*w*u^3)
    (v2 : w ≤ 2*a*u^2) (il : a*u^2-A*u^3 ≤ w) (iu : w ≤ a*u^2+A*u^3)
    (q1 : u^2*(1-u^4) ≤ s) (q2 : s ≤ u^2) (q3 : u^3*(1-u^4) ≤ t) :
    a*s - A*t ≤ w' ∧ w' ≤ a*s + A*t := by
  obtain ⟨fl,fu⟩ := frac_bounds w0
  have A0 : 0 < A := by have := sq_nonneg a; linarith
  have u5 : 0 < u^5 := by positivity
  have u6 : u^6 ≤ u^5 := pow_le_pow_of_le_one u0.le u1 (by norm_num)
  have Kw : K*w*u^3 ≤ 2*(a*K*u^5) := by
    calc K*w*u^3 ≤ K*(2*a*u^2)*u^3 := by gcongr
      _ = _ := by ring
  have aA5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left A1 a0.le) u5.le
  have A2 : A^2*u^6 ≤ a*A*u^5 := by
    calc A^2*u^6 = A*u*(A*u^5) := by ring
      _ ≤ a*(A*u^5) := mul_le_mul_of_nonneg_right Au (by positivity)
      _ = _ := by ring
  have usq : u^2 ≤ a/4 := by
    calc u^2 = u*u := by ring
      _ ≤ 1*(a/4) := mul_le_mul u1 (by linarith) u0.le one_pos.le
      _ = _ := one_mul _
  have A7 : A*u^7 ≤ a*A*u^5/4 := by
    calc A*u^7 = u^2*(A*u^5) := by ring
      _ ≤ a/4*(A*u^5) := mul_le_mul_of_nonneg_right usq (by positivity)
      _ = _ := by ring
  have r : A*(u^3*(1-u^4)) ≤ A*t := mul_le_mul_of_nonneg_left q3 A0.le
  have ex' : A*(u^3*(1-u^4)) = A*u^3 - A*u^7 := by ring
  have ex2 : a*(4*K+1+8*a^2)*u^5 = 4*(a*K*u^5) + a*u^5 + 8*(a^3*u^5) := by ring
  have z1 : 0 < a*u^5 := by positivity
  have z2 : 0 < a^3*u^5 := by positivity
  have z3 : 0 < a*K*u^5 := by positivity
  have z4 : 0 ≤ A^2*u^6 := by positivity
  have z5 : 0 < a*A*u^5 := by positivity
  have k1 : a*u^2 ≤ 1/4 := by
    calc a*u^2 = 4*a*u*u/4 := by ring
      _ ≤ 1*1/4 := by gcongr
      _ = _ := by norm_num
  have k2 : A*u^3 ≤ a*u^2 := by
    calc A*u^3 = A*u*u^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right Au (by positivity)
  have k3 : 0 < A*u^3 := by positivity
  constructor
  · have mono := square_mono il (by linarith)
    have r' : a*s ≤ a*u^2 := mul_le_mul_of_nonneg_left q2 a0.le
    have ex : (a*u^2-A*u^3) - (a*u^2-A*u^3)^2 =
        a*u^2 - A*u^3 - a^2*u^4 + 2*(a*A*u^5) - A^2*u^6 := by ring
    linarith
  · have mono := square_mono iu (by linarith)
    have w3 : w^3 ≤ 8*(a^3*u^5) := by
      calc w^3 ≤ (2*a*u^2)^3 := pow_le_pow_left₀ w0.le v2 3
        _ = 8*a^3*u^6 := by ring
        _ ≤ 8*a^3*u^5 := mul_le_mul_of_nonneg_left u6 (by positivity)
        _ = _ := by ring
    have r' : a*(u^2*(1-u^4)) ≤ a*s := mul_le_mul_of_nonneg_left q1 a0.le
    have ex : (a*u^2+A*u^3) - (a*u^2+A*u^3)^2 =
        a*u^2 + A*u^3 - a^2*u^4 - 2*(a*A*u^5) - A^2*u^6 := by ring
    have ex3 : a*(u^2*(1-u^4)) = a*u^2 - a*u^6 := by ring
    have k6 : a*u^6 ≤ a*u^5 := mul_le_mul_of_nonneg_left u6 a0.le
    linarith

end SignLaws.Line
