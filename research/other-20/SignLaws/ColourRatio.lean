import SignLaws.Coloured
import AllRatioUpper

/-! # An exponential bound for the ratios of the coloured partition numbers -/
noncomputable section
open Real Filter Topology Finset
namespace SignLaws.Growth
open OPAC038 OPAC038.Limit OPAC038.Moment OPAC038.Singletons OPAC038.Tilt.ExactDegree

variable {c : ℕ} {q : ℕ → ℕ}

namespace Upper

def co (q : ℕ → ℕ) (n : ℕ) := √(n:ℝ) * (q n:ℝ) / (acc q n:ℝ)
def prim (q : ℕ → ℕ) (n : ℕ) := log (acc q n:ℝ) - log (√(n:ℝ))

theorem recover (h : Law c q) {n : ℕ} (hn : 0 < n) : (q n:ℝ) = co q n * exp (prim q n) := by
  have a := h.pacc n
  have r : 0 < √(n:ℝ) := by positivity
  rw [prim,Real.exp_sub,Real.exp_log a,Real.exp_log r,co]
  field_simp

theorem slope_large (h : Law c q) :
    ∀ᶠ i : ℕ in atTop, (3/4)*(√c*alpha) ≤ √(i:ℝ) * (prim q i - prim q (i-1)) := by
  have b : 0 < √c*alpha := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast h.pos)) alpha_pos
  have u := h.slope_limit.eventually
    (lt_mem_nhds (by linarith : (7/8)*(√c*alpha) < √c*alpha))
  have e := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop Limit.grow_sqrt
  filter_upwards [u,e.eventually (gt_mem_nhds (show 0 < (1/8)*(√c*alpha) by positivity)),
    eventually_ge_atTop 2] with i a b h
  have pos : 0 < (i:ℝ) := by exact_mod_cast (by omega : 0 < i)
  have z := mul_le_mul_of_nonneg_left (Ratio.log_succ h) (Real.sqrt_nonneg (i:ℝ))
  have q : √(i:ℝ)*(2/(i:ℝ)) = 2/√(i:ℝ) := by
    rw [←mul_div_assoc,div_eq_div_iff pos.ne' (by positivity),mul_right_comm,
      Real.mul_self_sqrt pos.le,mul_comm]
  rw [q] at z
  unfold slope step at a
  unfold prim
  linarith only [a,z.trans b.le]

theorem regular (h : Law c q) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ i : ℕ, k ≤ i →
      (3/4)*(√c*alpha) ≤ co q i ∧ co q i ≤ (5/4)*(√c*alpha) ∧
      (3/4)*(√c*alpha) ≤ √(i:ℝ) * (prim q i - prim q (i-1)) := by
  have v : Tendsto (co q) atTop (𝓝 (√c*alpha)) := h.cum_law
  have b : 0 < √c*alpha := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast h.pos)) alpha_pos
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((v.eventually
    (lt_mem_nhds (by linarith : 3/4 * (√c*alpha) < √c*alpha))).and
    ((v.eventually (gt_mem_nhds (by linarith : √c*alpha < 5/4 * (√c*alpha)))).and
      (slope_large h)))
  refine ⟨k+2,by omega,fun i hi => ?_⟩
  obtain ⟨l,u,p⟩ := hk i (by omega)
  exact ⟨l.le,u.le,p⟩

theorem sum_lower {d : ℝ} (hd : 0 ≤ d) {k a n : ℕ} (hk : 2 ≤ k) (ha : k ≤ a) (hn : a ≤ n)
    (law : ∀ i : ℕ, k ≤ i → d ≤ √(i:ℝ) * (prim q i - prim q (i-1))) :
    ((n:ℝ) - a) * (d/√(n:ℝ)) ≤ prim q n - prim q a := by
  let F (i : ℕ) := prim q (a+i)
  have lp : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have local_bound (i : ℕ) (hi : i ∈ range (n-a)) : d/√(n:ℝ) ≤ F (i+1) - F i := by
    rw [mem_range] at hi
    have g := law (a+i+1) (by omega)
    rw [Nat.add_sub_cancel_right,Nat.add_assoc a i 1] at g
    have ip := Real.sqrt_pos_of_pos (show 0 < ((a+(i+1):ℕ):ℝ) by positivity)
    rw [mul_comm,← div_le_iff₀ ip] at g
    refine le_trans ?_ g
    exact div_le_div_of_nonneg_left hd ip
      (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : a+(i+1) ≤ n)))
  have b := sum_le_sum local_bound
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hn] at b
  unfold F at b
  rwa [Nat.add_sub_of_le hn,Nat.add_zero] at b

theorem bound (h : Law c q) {k n j : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (law : ∀ i : ℕ, k ≤ i →
      (3/4)*(√c*alpha) ≤ co q i ∧ co q i ≤ (5/4)*(√c*alpha) ∧
      (3/4)*(√c*alpha) ≤ √(i:ℝ) * (prim q i - prim q (i-1)))
    (small : exp ((k:ℝ) * ((3/4)*(√c*alpha)/√(n:ℝ))) ≤ 6/5) (hj : j ≤ n) :
    (q (n-j):ℝ) ≤ (q n:ℝ) * (2*exp (-((3/4)*(√c*alpha)*(j:ℝ)/√(n:ℝ)))) := by
  let a := max k (n-j)
  have ak : k ≤ a := le_max_left _ _
  have an : a ≤ n := max_le hn (Nat.sub_le _ _)
  have r : (q (n-j):ℝ) ≤ q a := by exact_mod_cast h.mono (le_max_right k (n-j))
  let d := (3/4)*(√c*alpha)/√(n:ℝ)
  have ap := alpha_pos
  have dp : 0 ≤ d := by unfold d; positivity
  have x : ((n:ℝ)-a)*d ≤ prim q n - prim q a :=
    sum_lower (by positivity) hk ak an (fun i hi => (law i hi).2.2)
  have y : (a:ℝ) + j ≤ n + (k:ℝ) := by exact_mod_cast (show a+j ≤ n+k by unfold a;omega)
  have g : prim q a ≤ prim q n + -((3/4)*(√c*alpha)*(j:ℝ)/√(n:ℝ)) + (k:ℝ)*d := by
    rw [mul_div_right_comm]
    change prim q a ≤ prim q n + -(d * j) + k*d
    linarith only [x,mul_le_mul_of_nonneg_right y dp]
  have b := Real.exp_le_exp.mpr g
  rw [Real.exp_add,Real.exp_add] at b
  have z := b.trans (mul_le_mul_of_nonneg_left small (by positivity))
  have u : co q a * (6/5) ≤ co q n * 2 := by linarith only [(law a ak).2.1,(law n hn).1]
  refine r.trans ?_
  rw [recover h (by omega : 0 < a),recover h (by omega : 0 < n)]
  have w : 0 ≤ co q a := by unfold co;positivity
  refine (mul_le_mul_of_nonneg_left z w).trans ?_
  convert mul_le_mul_of_nonneg_right u (by positivity :
    0 ≤ exp (prim q n)*exp (-((3/4)*(√c*alpha)*(j:ℝ)/√(n:ℝ)))) using 1 <;> ring
end Upper

theorem Law.upper (h : Law c q) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ n →
    (q (n-j):ℝ) ≤ (q n:ℝ) * (2*exp (-((3/4)*(√c*alpha)*(j:ℝ)/√(n:ℝ)))) := by
  obtain ⟨k,hk,law⟩ := Upper.regular h
  have s := ((tendsto_const_nhds (x:=(3/4)*(√c*alpha))).div_atTop Limit.grow_sqrt).const_mul (k:ℝ)
  have e := s.rexp
  rw [mul_zero,exp_zero] at e
  filter_upwards [eventually_ge_atTop k,e.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 6/5))]
    with n hn small
  exact fun j hj => Upper.bound h hk hn law small hj

/-- The same bound with the scale of one colour. -/
theorem Law.upper_scale (h : Law c q) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ n →
    (q (n-j):ℝ) ≤ (q n:ℝ) * (2*exp (-(2/3*(j:ℝ)/lengthScale (n/c)))) := by
  have cr : (0:ℝ) < c := by exact_mod_cast h.pos
  filter_upwards [h.upper,(Nat.tendsto_div_const_atTop h.pos.ne').eventually
    (eventually_ge_atTop 4)] with n H n4
  intro j hj
  refine (H j hj).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)) (Nat.cast_nonneg _))
  have m4 : (4:ℝ) ≤ ((n/c:ℕ):ℝ) := by exact_mod_cast n4
  have np : 0 < n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · subst e; simp at n4
    · exact e
  have nr : (0:ℝ) < √(n:ℝ) := by positivity
  have L0 : (0:ℝ) < lengthScale (n/c) := by exact_mod_cast length_positive (by omega : 0 < n/c)
  have lb := (length_bounds (n/c)).1
  rw [div_le_iff₀ alpha_pos] at lb
  have nu : (n:ℝ) ≤ (c:ℝ)*(((n/c:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ n h.pos).le
  have key : √(n:ℝ) ≤ 9/8*(√c*√((n/c:ℕ):ℝ)) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,mul_pow,Real.sq_sqrt cr.le,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [nu,mul_le_mul_of_nonneg_left m4 cr.le]
  have k2 : 2/3*√(n:ℝ) ≤ 3/4*(√c*alpha)*lengthScale (n/c) := by
    have := mul_le_mul_of_nonneg_left lb (Real.sqrt_nonneg (c:ℝ))
    linarith only [key,this]
  rw [div_le_div_iff₀ L0 nr]
  have := mul_le_mul_of_nonneg_right k2 (Nat.cast_nonneg (α:=ℝ) j)
  linarith only [this]

end SignLaws.Growth
