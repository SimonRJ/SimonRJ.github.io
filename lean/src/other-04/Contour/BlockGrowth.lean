import Contour.GapScales

/-!
The multiplicity rule: a logarithmic initial block, the nearest positive odd
first increment with ties down, and ceilings until the first crossing.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
variable [Setup]

namespace Growth
open Sweep
variable {u n M p r : ℕ}

def step (M : ℕ) : ℝ := (log (rt M))^(-(1/3:ℝ))

/-- The initial index beyond which every logarithmic error is small in terms
of the fixed ratio. -/
def onset : ℕ := 100000000 + ⌈(1/thin)^3⌉₊

theorem log_rt (h : 0 < M) : log (M:ℝ) ≤ log (rt M) :=
  log_le_log (by exact_mod_cast h) (rt_low M)

theorem log_large (h : onset ≤ u) (S : Sampling (index u) n M) :
    (10000:ℝ)^3 ≤ log (rt M) ∧ (1/thin)^3 ≤ log (rt M) := by
  let j := 8*index u-3
  have b : (2:ℝ)^j ≤ M := by exact_mod_cast (size_bracket S).1
  have jbound : (2:ℝ)*(10000^3 + ⌈(1/thin)^3⌉₊) ≤ j := by
    exact_mod_cast (show 2*(10000^3 + ⌈(1/thin)^3⌉₊) ≤ j by
      unfold j index; unfold onset at h; omega)
  have m := (log_le_log (by positivity) b).trans (log_rt (by have := big_M S; omega))
  rw [log_pow] at m
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at a
  have w := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)
  have c := Nat.le_ceil ((1/thin)^3)
  have c' : (0:ℝ) ≤ ⌈(1/thin)^3⌉₊ := Nat.cast_nonneg _
  constructor <;> linarith only [m,jbound,w,c,c']

theorem step_fine (h : onset ≤ u) (S : Sampling (index u) n M) :
    0 < step M ∧ step M ≤ thin := by
  have w := (log_large h S).2
  have p := thin_pos
  have t : 0 < log (rt M) := lt_of_lt_of_le (by positivity) w
  have c : 1/thin ≤ (log (rt M))^((1:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← rpow_mul_natCast t.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one]
    exact w
  rw [step,rpow_neg t.le,← one_div]
  refine ⟨by positivity,?_⟩
  exact (one_div_le_one_div_of_le (by positivity) c).trans_eq (one_div_one_div _)

theorem step_small (h : onset ≤ u) (S : Sampling (index u) n M) :
    0 < step M ∧ step M ≤ 1/400 := by
  obtain ⟨a,b⟩ := step_fine h S
  exact ⟨a,by linarith only [b,thin_le]⟩

end Growth

namespace Growth
open Sweep
variable {u n M : ℕ}
def firstSize (M : ℕ) := √(rt M) / (log (rt M))^5
def firstIndex (M : ℕ) := Nat.log 2 ⌊firstSize M⌋₊

/-- Logarithmic powers are small compared with a small power of the scale. -/
theorem power_room (hl : (10000:ℝ)^3 ≤ log (rt M)) (pm : 0 < rt M) :
    log (rt M) ^ 10 ≤ (rt M)^((1:ℝ)/3) := by
  let T := log (rt M)
  have p : 0 < T := by unfold T; linarith
  have w : T ≤ exp (T/30) := by
    have g := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ T/60)
      (show T/60 ≤ exp (T/60) by linarith [add_one_le_exp (T/60)]) 2
    rw [← exp_nat_mul] at g
    norm_num at g
    rw [show 2*(T/60) = T/30 by ring] at g
    linarith only [g,mul_le_mul_of_nonneg_right hl p.le,p]
  have a := pow_le_pow_left₀ p.le w 10
  rw [← exp_nat_mul] at a
  rw [rpow_def_of_pos pm]
  rwa [show log (rt M)*(1/3) = ↑(10:ℕ)*(T/30) by unfold T;push_cast;ring]

theorem first_bounds (h : onset ≤ u) (S : Sampling (index u) n M) :
    (2:ℝ)^(firstIndex M) ≤ firstSize M ∧ firstSize M < (2:ℝ)^(firstIndex M + 1) ∧
      (2:ℝ)^(firstIndex M) < goal M ∧ 2 ≤ step M * (2:ℝ)^(firstIndex M) ∧
      (400:ℝ) ≤ (2:ℝ)^(firstIndex M) := by
  let T := log (rt M)
  obtain ⟨hw,ht⟩ := log_large h S
  change (10000:ℝ)^3 ≤ T at hw
  change (1/thin)^3 ≤ T at ht
  have p : 0 < T := by linarith
  have big := big_M S
  have m : 0 < rt M := rt_pos (by omega)
  have one : 1 ≤ rt M := by exact_mod_cast rt_le (show 1 ≤ M by omega)
  have t : T^10 ≤ √(rt M) := by
    rw [sqrt_eq_rpow]
    exact (power_room hw m).trans (rpow_le_rpow_of_exponent_le one (by norm_num))
  have e : 1 ≤ T := by linarith only [hw]
  have lo : 1 ≤ firstSize M := by
    change (1:ℝ) ≤ √(rt M)/T^5
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ e (by decide)).trans t
  have a : (2:ℝ)^(firstIndex M) ≤ firstSize M :=
    (show (2:ℝ)^(firstIndex M) ≤ ⌊firstSize M⌋₊ by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr lo).ne').trans
      (Nat.floor_le (by linarith))
  have b : firstSize M < (2:ℝ)^(firstIndex M + 1) := by
    have e := Nat.lt_pow_succ_log_self (by decide : 1<2) ⌊firstSize M⌋₊
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast e)
  have c : T^5 ≤ firstSize M := by
    change T^5 ≤ √(rt M)/T^5
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact t
  have low : T^5 ≤ 2*(2:ℝ)^(firstIndex M) := by
    rw [pow_succ] at b
    linarith only [b,c]
  have t4 : (10000:ℝ)^12 ≤ T^4 := by
    have v := pow_le_pow_left₀ (by norm_num) hw 4
    norm_num at v ⊢
    exact v
  have lowT : 10000*T ≤ (2:ℝ)^(firstIndex M) := by
    have v := mul_le_mul_of_nonneg_right t4 p.le
    have w : T^5 = T^4*T := by ring
    rw [← w] at v
    linarith only [low,v,p]
  have gs : firstSize M < goal M := by
    have q : 0 < √(gam/Saddle.alpha) :=
      Real.sqrt_pos.2 (div_pos gam_pos Saddle.alpha_pos)
    have k : 1 < √(gam/Saddle.alpha) * T^5 := by
      have th := thin_pos
      have g : gam/2 ≤ √(gam/Saddle.alpha) := by
        apply Real.le_sqrt_of_sq_le
        rw [le_div_iff₀ Saddle.alpha_pos]
        nlinarith only [gam_pos,gam_lt,Saddle.alpha_bounds.2,sq_nonneg gam,Saddle.alpha_pos]
      have v : 1/thin ≤ T := by
        have x : 1 ≤ 1/thin := by
          rw [le_div_iff₀ th]; linarith only [thin_le]
        exact (le_self_pow₀ x (by decide)).trans ht
      have w : T ≤ T^5 := le_self_pow₀ e (by decide)
      have z := thin_gam
      rw [div_le_iff₀ th] at v
      have y := mul_le_mul_of_nonneg_left z p.le
      have r := mul_le_mul g w p.le q.le
      linarith only [v,y,r]
    change √(rt M)/T^5 < √(gam/Saddle.alpha)*√(rt M)
    rw [div_lt_iff₀ (by positivity)]
    have r := Real.sqrt_pos.2 m
    linarith only [mul_lt_mul_of_pos_right k r]
  refine ⟨a,b,a.trans_lt gs,?_,by linarith only [lowT,hw]⟩
  have s := (step_small h S).1
  have cu : step M * T^((1:ℝ)/3) = 1 := by
    rw [step,rpow_neg p.le]
    exact inv_mul_cancel₀ (rpow_pos_of_pos p _).ne'
  have le : T^((1:ℝ)/3) ≤ T := by
    have v := rpow_le_rpow_of_exponent_le e (show (1:ℝ)/3 ≤ 1 by norm_num)
    rwa [rpow_one] at v
  have v := mul_le_mul_of_nonneg_left (le.trans (show T ≤ (2:ℝ)^(firstIndex M)/10000 by
    linarith only [lowT])) s.le
  linarith only [v,cu]

end Growth

namespace Growth
open Sweep
variable {u M p : ℕ}

def nextOdd (x : ℝ) := 2*⌈(x-2)/2⌉₊ + 1

theorem odd_bounds {x : ℝ} (p : 0 < x) :
    nextOdd x % 2 = 1 ∧ (nextOdd x:ℝ) - 1 < x ∧ x ≤ (nextOdd x:ℝ)+1 := by
  unfold nextOdd
  refine ⟨by omega,?_,?_⟩
  · push_cast
    by_cases a : 0 ≤ (x-2)/2
    · linarith only [Nat.ceil_lt_add_one a]
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge a),Nat.cast_zero];linarith
  · push_cast
    linarith only [Nat.le_ceil ((x-2)/2)]

/-- The tail starts after the first odd increment. -/
inductive Tail (M : ℕ) : ℕ → List ℕ → Prop
  | stop (p : ℕ) (h : goal M ≤ (p:ℝ)) : Tail M p []
  | more (p : ℕ) (t : List ℕ) (h : (p:ℝ) < goal M)
    (g : Tail M (p+⌈step M*p⌉₊) t) : Tail M p (⌈step M*p⌉₊ :: t)

def second (M : ℕ) := nextOdd (step M * ↑(2^firstIndex M : ℕ))

structure Recipe (M : ℕ) (t : List ℕ) : Prop where
  follows : Tail M (2^firstIndex M+second M) t
  pos : ∀ i ∈ t, 1 ≤ i
  lower : goal M ≤ (↑(2^firstIndex M+second M+t.sum):ℝ)
  upper : Cap (2^firstIndex M+second M+t.sum) M
  square : (2^firstIndex M+second M+t.sum)^2 ≤ M

end Growth

end Contour.Tilt
