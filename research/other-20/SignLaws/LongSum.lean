import SignLaws.LongIndep
import SignLaws.LongLead

/-!
# Sums over the possible leading places

The sum over the leading places of the main terms is a Riemann sum for an exponential integral.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long

/-- The sum of the weights from the distance `m` on. -/
def Y (r : ℝ) (m : ℤ) : ℝ := exp (-(r*m))/(2*sinh (r/2))

theorem Y_pos {r : ℝ} (hr : 0 < r) (m : ℤ) : 0 < Y r m := by
  have : 0 < sinh (r/2) := sinh_pos_iff.mpr (by positivity)
  unfold Y; positivity

/-- The weight at the distance `m`. -/
def qd (r : ℝ) (m : ℤ) : ℝ := exp (-(r*((m:ℝ)+1/2)))

theorem q_dst (n i : ℕ) : q n i = qd (rate n) (dst n i) := by unfold q qd; rw [dst_site]

theorem Y_step {r : ℝ} (hr : 0 < r) (m : ℤ) : Y r m - Y r (m+1) = qd r m := by
  have s : 0 < sinh (r/2) := sinh_pos_iff.mpr (by positivity)
  unfold Y qd
  rw [← sub_div,div_eq_iff (by positivity)]
  have e1 : exp (-(r*m)) = exp (-(r*((m:ℝ)+1/2)))*exp (r/2) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (-(r*((m+1:ℤ):ℝ))) = exp (-(r*((m:ℝ)+1/2)))*exp (-(r/2)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [e1,e2,sinh_eq]; ring

theorem Y_shift (r : ℝ) (m a : ℤ) : Y r (m-a) = Y r m*exp (r*a) := by
  unfold Y
  rw [div_mul_eq_mul_div,← exp_add]; congr 2; push_cast; ring

theorem Y_anti {r : ℝ} (hr : 0 < r) {a b : ℤ} (h : a ≤ b) : Y r b ≤ Y r a := by
  have s : 0 < sinh (r/2) := sinh_pos_iff.mpr (by positivity)
  unfold Y
  have : (a:ℝ) ≤ b := by exact_mod_cast h
  have : exp (-(r*b)) ≤ exp (-(r*a)) := exp_le_exp.mpr (by nlinarith)
  gcongr

theorem qd_pos (r : ℝ) (m : ℤ) : 0 < qd r m := exp_pos _

theorem int_tele (f : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ m ∈ Ico a b, (f m - f (m+1)) = f a - f b := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, b = a+j := ⟨(b-a).toNat,by omega⟩
  clear h
  induction j with
  | zero => simp
  | succ j ih =>
    have : Ico a (a+((j+1:ℕ):ℤ)) = insert (a+j) (Ico a (a+j)) := by
      ext v; simp only [mem_Ico,mem_insert]; push_cast; omega
    rw [this,sum_insert (by simp),ih]
    push_cast
    rw [← add_assoc]; ring

theorem qd_sum {r : ℝ} (hr : 0 < r) {a b : ℤ} (h : a ≤ b) :
    ∑ m ∈ Ico a b, qd r m = Y r a - Y r b := by
  rw [← int_tele (Y r) h]
  exact sum_congr rfl fun m _ => (Y_step hr m).symm

/-- Riemann sums for the exponential integral. -/
theorem riemann {r a : ℝ} (hr : 0 < r) (ha : 0 < a) {u v : ℤ} (h : u ≤ v) :
    a*∑ m ∈ Ico u v, qd r m*exp (-(a*Y r m)) ≤ exp (-(a*Y r v)) - exp (-(a*Y r u)) ∧
    exp (-(a*Y r v)) - exp (-(a*Y r u)) ≤
      exp (a*qd r u)*(a*∑ m ∈ Ico u v, qd r m*exp (-(a*Y r m))) := by
  have t := int_tele (fun m => -exp (-(a*Y r m))) h
  have t' : exp (-(a*Y r v)) - exp (-(a*Y r u)) =
      ∑ m ∈ Ico u v, (exp (-(a*Y r (m+1))) - exp (-(a*Y r m))) := by
    beta_reduce at t
    rw [show exp (-(a*Y r v)) - exp (-(a*Y r u)) = -exp (-(a*Y r u)) - -exp (-(a*Y r v)) by ring,← t]
    exact sum_congr rfl fun m _ => by ring
  have e (m : ℤ) : exp (-(a*Y r (m+1))) = exp (-(a*Y r m))*exp (a*qd r m) := by
    rw [← exp_add,← Y_step hr]; congr 1; ring
  rw [t',mul_sum,mul_sum]
  constructor
  · refine sum_le_sum fun m _ => ?_
    rw [e]
    have := add_one_le_exp (a*qd r m)
    have := mul_le_mul_of_nonneg_left this (exp_pos (-(a*Y r m))).le
    linarith
  · refine sum_le_sum fun m hm => ?_
    rw [e]
    have um := (mem_Ico.mp hm).1
    have q0 := qd_pos r m
    have mono : exp (a*qd r m) ≤ exp (a*qd r u) := by
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ha.le
      unfold qd
      have : (u:ℝ) ≤ m := by exact_mod_cast um
      exact exp_le_exp.mpr (by nlinarith)
    -- exp x - 1 ≤ x exp x
    have x1 : exp (a*qd r m) - 1 ≤ a*qd r m*exp (a*qd r m) := by
      have := add_one_le_exp (-(a*qd r m))
      have := mul_le_mul_of_nonneg_right this (exp_pos (a*qd r m)).le
      rw [← exp_add,neg_add_cancel,exp_zero] at this
      linarith
    have x2 : exp (a*qd r m) - 1 ≤ a*qd r m*exp (a*qd r u) :=
      x1.trans (mul_le_mul_of_nonneg_left mono (by positivity))
    have := mul_le_mul_of_nonneg_left x2 (exp_pos (-(a*Y r m))).le
    linarith

/-- A product of factors close to one. -/
theorem prod_near {ι : Type} (s : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : δ ≤ 1/2)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ δ) :
    exp (-((1+2*δ)*∑ i ∈ s, x i)) ≤ ∏ i ∈ s, (1-x i) ∧
      ∏ i ∈ s, (1-x i) ≤ exp (-∑ i ∈ s, x i) := by
  constructor
  · rw [mul_sum,← sum_neg_distrib,exp_sum]
    refine prod_le_prod (fun i _ => (exp_pos _).le) fun i hi => ?_
    have a := h0 i hi
    have b := h1 i hi
    have p : 0 < 1-x i := by linarith
    rw [← le_log_iff_exp_le p]
    have := one_sub_inv_le_log_of_pos p
    refine le_trans ?_ this
    have : 1-(1-x i)⁻¹ = -(x i/(1-x i)) := by field_simp
    rw [this,neg_le_neg_iff,div_le_iff₀ p]
    nlinarith [mul_nonneg a (sub_nonneg.mpr b),mul_nonneg a a]
  · rw [← sum_neg_distrib,exp_sum]
    refine prod_le_prod (fun i hi => by linarith [h1 i hi]) fun i _ => ?_
    have := add_one_le_exp (-x i)
    linarith

/-- The first distance in the window. -/
def lo (n : ℕ) (T : ℝ) : ℤ := ⌈(log (sc n) - T)/rate n - 1/2⌉
/-- The first distance above the window. -/
def hi (n : ℕ) : ℤ := ⌊3*log (sc n)/rate n - 1/2⌋ + 1

theorem mem_win {n : ℕ} (hn : 0 < n) {T : ℝ} {i : ℕ} :
    i ∈ win n T ↔ i < 2*n ∧ lo n T ≤ dst n i ∧ dst n i < hi n := by
  have r := rate_pos hn
  unfold win lo hi
  rw [mem_filter,mem_range,dst_site,Int.ceil_le,Int.lt_add_one_iff,Int.le_floor]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · rw [sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀' r,← sub_le_iff_le_add]
  · rw [le_sub_iff_add_le,le_div_iff₀' r]

theorem scale_facts (T : ℝ) : ∀ᶠ n : ℕ in atTop, 0 ≤ lo n T ∧ lo n T ≤ hi n ∧ hi n ≤ n := by
  have l := tendsto_log_atTop.comp sc_top
  have near := near_window 1
  filter_upwards [l.eventually_ge_atTop (T+1),l.eventually_ge_atTop (-T+3),
    rate_zero.eventually_le_const one_pos,near,near_le,eventually_gt_atTop 0] with n h1 h1' h2 h3 h4 hn
  simp only [Function.comp] at h1 h1'
  have r := rate_pos hn
  refine ⟨?_,?_,?_⟩
  · unfold lo
    apply Int.ceil_nonneg
    have : 1 ≤ (log (sc n)-T)/rate n := by rw [le_div_iff₀ r]; linarith
    linarith
  · unfold lo hi
    rw [Int.ceil_le]
    have := (Int.lt_floor_add_one (3*log (sc n)/rate n - 1/2)).le
    push_cast
    refine le_trans ?_ this
    have : (log (sc n) - T)/rate n ≤ 3*log (sc n)/rate n := by
      apply div_le_div_of_nonneg_right _ r.le
      linarith
    linarith
  · unfold hi
    rw [Int.add_one_le_iff,Int.floor_lt]
    have e : 3*log (sc n)/rate n = 3*sc n*log (sc n) := by
      rw [sc_rate]; field_simp; ring
    rw [e]
    push_cast at h3 ⊢
    linarith

theorem sum_win {n : ℕ} (hn : 0 < n) {T : ℝ} (h0 : 0 ≤ lo n T) (h1 : hi n ≤ n) (g : ℕ → ℝ) :
    ∑ i ∈ win n T, g i =
      ∑ m ∈ Ico (lo n T) (hi n), (g (n+m.toNat) + g (n-1-m.toNat)) := by
  have sp := sum_filter_add_sum_filter_not (win n T) (fun i => n ≤ i) g
  rw [← sp,sum_add_distrib]
  congr 1
  · refine sum_nbij' (fun i : ℕ => (i:ℤ)-n) (fun m => n+m.toNat) ?_ ?_ ?_ ?_ ?_
    · intro i hi'
      rw [mem_filter,mem_win hn] at hi'
      unfold dst at hi'; rw [if_pos hi'.2] at hi'
      beta_reduce; rw [mem_Ico]; omega
    · intro m hm
      rw [mem_Ico] at hm
      beta_reduce
      rw [mem_filter,mem_win hn]
      unfold dst; rw [if_pos (by omega)]; omega
    · intro i hi'
      have := (mem_filter.mp hi').2
      beta_reduce; omega
    · intro m hm
      rw [mem_Ico] at hm
      beta_reduce; omega
    · intro i hi'
      have := (mem_filter.mp hi').2
      beta_reduce; congr 1; omega
  · refine sum_nbij' (fun i : ℕ => (n:ℤ)-1-i) (fun m => n-1-m.toNat) ?_ ?_ ?_ ?_ ?_
    · intro i hi'
      rw [mem_filter,mem_win hn] at hi'
      unfold dst at hi'; rw [if_neg hi'.2] at hi'
      beta_reduce; rw [mem_Ico]; omega
    · intro m hm
      rw [mem_Ico] at hm
      beta_reduce
      rw [mem_filter,mem_win hn]
      unfold dst; rw [if_neg (by omega)]; omega
    · intro i hi'
      have := (mem_filter.mp hi').2
      beta_reduce; omega
    · intro m hm
      rw [mem_Ico] at hm
      beta_reduce; omega
    · intro i hi'
      have := (mem_filter.mp hi').2
      beta_reduce; congr 1; omega

theorem dst_up (n : ℕ) {m : ℤ} (h : 0 ≤ m) : dst n (n+m.toNat) = m := by
  unfold dst; rw [if_pos (by omega)]; omega
theorem dst_down (n : ℕ) {m : ℤ} (h : 0 ≤ m) (h' : m < n) : dst n (n-1-m.toNat) = m := by
  unfold dst; rw [if_neg (by omega)]; omega

end SignLaws.Long
