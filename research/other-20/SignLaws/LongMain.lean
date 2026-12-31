import SignLaws.LongSum

/-!
# The main terms

The sum over the leading places tends to an elementary integral as soon as the exponents
are asymptotic to a multiple of the tail sums.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long

theorem sinh_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : sinh x ≤ 2*x := by
  have a := Real.abs_exp_sub_one_sub_id_le (x:=x) (by rwa [abs_of_nonneg h0])
  have b := add_one_le_exp (-x)
  have := (abs_le.mp a).2
  rw [sinh_eq]
  nlinarith

theorem Y_lo (T : ℝ) : ∀ᶠ n : ℕ in atTop, exp T/4 ≤ Y (rate n) (lo n T) ∧
    Y (rate n) (lo n T) ≤ 2*exp T := by
  filter_upwards [rate_zero.eventually_le_const one_pos,eventually_gt_atTop 0,
    sc_top.eventually_gt_atTop 0] with n h1 hn sp
  have r := rate_pos hn
  have e2 : exp (rate n/2) ≤ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x:=rate n/2) (by rw [abs_of_pos (by positivity)]; linarith)
    have := (abs_le.mp this).2
    nlinarith
  have sb : rate n ≤ 2*sinh (rate n/2) ∧ 2*sinh (rate n/2) ≤ 2*rate n := by
    have a := Real.self_le_sinh_iff.mpr (show 0 ≤ rate n/2 by positivity)
    have b := sinh_two (show 0 ≤ rate n/2 by positivity) (by linarith)
    constructor <;> linarith
  have s0 : 0 < 2*sinh (rate n/2) := by linarith
  have l1 : (log (sc n) - T)/rate n - 1/2 ≤ lo n T := Int.le_ceil _
  have l2 : (lo n T:ℝ) < (log (sc n) - T)/rate n - 1/2 + 1 := Int.ceil_lt_add_one _
  have eT : exp (T - log (sc n)) = exp T*rate n := by rw [exp_sub,exp_log sp,sc_rate]; ring
  have cancel : rate n*((log (sc n) - T)/rate n) = log (sc n) - T := by field_simp
  unfold Y
  constructor
  · rw [le_div_iff₀ s0]
    have : exp T*rate n*exp (-(rate n/2)) ≤ exp (-(rate n*lo n T)) := by
      rw [← eT,← exp_add]; apply exp_le_exp.mpr; nlinarith
    have h : 1/2 ≤ exp (-(rate n/2)) := by
      rw [exp_neg,one_div]; exact inv_anti₀ (exp_pos _) e2
    calc exp T/4*(2*sinh (rate n/2)) ≤ exp T/4*(2*rate n) :=
          mul_le_mul_of_nonneg_left sb.2 (by positivity)
      _ = exp T*rate n*(1/2) := by ring
      _ ≤ exp T*rate n*exp (-(rate n/2)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := this
  · rw [div_le_iff₀ s0]
    have : exp (-(rate n*lo n T)) ≤ exp T*rate n*exp (rate n/2) := by
      rw [← eT,← exp_add]; apply exp_le_exp.mpr; nlinarith
    calc _ ≤ _ := this
      _ ≤ exp T*rate n*2 := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 2*exp T*rate n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sb.1 (by positivity)

theorem Y_hi {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n : ℕ in atTop, Y (rate n) (hi n) ≤ ρ := by
  have l := tendsto_log_atTop.comp sc_top
  filter_upwards [Y_lo (log ρ - log 2),l.eventually_ge_atTop (-(log ρ - log 2)/2 + 1),
    rate_zero.eventually_le_const one_pos,eventually_gt_atTop 0] with n h1 h3 h4 hn
  simp only [Function.comp] at h3
  have r := rate_pos hn
  refine (Y_anti r ?_).trans (h1.2.trans ?_)
  · unfold lo hi
    rw [Int.ceil_le]
    have := (Int.lt_floor_add_one (3*log (sc n)/rate n - 1/2)).le
    push_cast
    refine le_trans ?_ this
    have : (log (sc n) - (log ρ - log 2))/rate n ≤ 3*log (sc n)/rate n := by
      apply div_le_div_of_nonneg_right _ r.le
      linarith
    linarith
  · rw [exp_sub,exp_log hρ,exp_log two_pos]; linarith

theorem win_mono {n : ℕ} {T T' : ℝ} (h : T' ≤ T) : win n T' ⊆ win n T := by
  intro i hi
  obtain ⟨a,b,c⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨a,by linarith,c⟩

theorem qd_lo {n : ℕ} {T T' : ℝ} (hn : 0 < n) (sp : 0 < sc n) (h : T' ≤ T) :
    qd (rate n) (lo n T') ≤ exp T*rate n := by
  have r := rate_pos hn
  have l1 : (log (sc n) - T')/rate n - 1/2 ≤ lo n T' := Int.le_ceil _
  have eT : exp T*rate n = exp (T - log (sc n)) := by
    rw [exp_sub,exp_log sp,sc_rate]; ring
  unfold qd
  rw [eT]
  apply exp_le_exp.mpr
  have cancel : rate n*((log (sc n) - T')/rate n) = log (sc n) - T' := by field_simp
  have := mul_le_mul_of_nonneg_left l1 r.le
  rw [mul_sub,cancel] at this
  linarith

theorem finale {a ε ρ Q X : ℝ} (ha : 0 < a) (ea : 0 < ε*a) (ρ0 : 0 < ρ)
    (ρ1 : exp ρ ≤ 1+ε*a/2) (ρ2 : 1-ε*a/4 ≤ exp (-(4*ρ))) (aQ1 : a*Q ≤ 1) (aQ0 : 0 ≤ a*Q)
    (aQ2 : exp (-ρ) - ε*a/4 ≤ exp ρ*(a*Q)) (low : exp (-(2*ρ))*(2*Q) ≤ X)
    (up : X ≤ exp ρ*(2*Q)) : |X - 2/a| ≤ ε := by
  have e1 : exp (-(2*ρ)) = exp (-(3*ρ))*exp ρ := by rw [← exp_add]; ring_nf
  have e2 : exp (-(3*ρ))*exp (-ρ) = exp (-(4*ρ)) := by rw [← exp_add]; ring_nf
  have e3 : exp (-(3*ρ)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have L : 1 - ε*a/2 ≤ exp (-(2*ρ))*(a*Q) := by
    have := mul_le_mul_of_nonneg_left aQ2 (exp_pos (-(3*ρ))).le
    rw [mul_sub,e2] at this
    have h : exp (-(3*ρ))*(ε*a/4) ≤ ε*a/4 := mul_le_of_le_one_left (by positivity) e3
    rw [e1,mul_assoc]; linarith
  have U : exp ρ*(a*Q) ≤ 1+ε*a/2 := (mul_le_of_le_one_right (exp_pos _).le aQ1).trans ρ1
  have x1 : a*X ≤ 2+ε*a := by
    have := mul_le_mul_of_nonneg_left up ha.le
    linarith
  have x2 : 2-ε*a ≤ a*X := by
    have := mul_le_mul_of_nonneg_left low ha.le
    linarith
  have z : X - 2/a = (a*X-2)/a := by field_simp; ring
  rw [z,abs_div,abs_of_pos ha,div_le_iff₀ ha,abs_le]
  constructor <;> linarith

set_option maxHeartbeats 400000 in
theorem leader_sum {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ T₀ : ℝ,
    ∀ T' ≥ T₀, ∀ T ≥ T', ∀ᶠ n : ℕ in atTop, ∀ c : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ c i j ∧ c i j ≤ 2) →
      (∀ i ∈ win n T', |∑ j ∈ win n T \ {i}, c i j*q n j - a*Y (rate n) (dst n i)| ≤ ρ) →
      |∑ i ∈ win n T', q n i*∏ j ∈ win n T \ {i}, (1+(-c i j)*q n j) - 2/a| ≤ ε := by
  set ρ := min (log (1+ε*a/2)) (ε*a/16) with hρ
  have ea : 0 < ε*a := by positivity
  have ρ0 : 0 < ρ := lt_min (log_pos (by linarith)) (by positivity)
  have ρ1 : exp ρ ≤ 1+ε*a/2 := by
    rw [← le_log_iff_exp_le (by positivity)]; exact min_le_left _ _
  have ρ2 : 1-ε*a/4 ≤ exp (-(4*ρ)) := by
    have := add_one_le_exp (-(4*ρ))
    have := min_le_right (log (1+ε*a/2)) (ε*a/16)
    linarith
  obtain ⟨T₀,hT₀⟩ : ∃ T₀ : ℝ, ∀ T ≥ T₀, exp (-(a*(exp T/4))) ≤ ε*a/4 := by
    have : Tendsto (fun T : ℝ => exp (-(a*(exp T/4)))) atTop (𝓝 0) := by
      apply Real.tendsto_exp_neg_atTop_nhds_zero.comp
      exact (tendsto_exp_atTop.atTop_div_const (by norm_num)).const_mul_atTop ha
    exact eventually_atTop.mp (this.eventually_le_const (by positivity))
  refine ⟨ρ,ρ0,T₀,fun T' hT' T hT => ?_⟩
  have lim1 : Tendsto (fun n => 2*(exp T*rate n)) atTop (𝓝 0) := by
    simpa using (rate_zero.const_mul (exp T)).const_mul 2
  have lim2 : Tendsto (fun n => 2*(2*(exp T*rate n))*(a*(2*exp T')+ρ)) atTop (𝓝 0) := by
    simpa using (lim1.const_mul 2).mul_const (a*(2*exp T')+ρ)
  have lim3 : Tendsto (fun n => a*(exp T*rate n)) atTop (𝓝 0) := by
    simpa using (rate_zero.const_mul (exp T)).const_mul a
  filter_upwards [scale_facts T',Y_lo T',Y_hi (show 0 < ρ/a by positivity),
    lim1.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),lim2.eventually_le_const ρ0,
    lim3.eventually_le_const ρ0,sc_top.eventually_gt_atTop 0,eventually_gt_atTop 0]
    with n f1 f2 f3 f4 f5 f6 sp hn c hc hS
  have r := rate_pos hn
  set r' := rate n
  set M := ∑ i ∈ win n T', q n i*exp (-(a*Y r' (dst n i))) with hM
  have δ0 : 0 ≤ 2*(exp T*r') := by positivity
  -- each product
  have each (i : ℕ) (hi' : i ∈ win n T') :
      exp (-(2*ρ))*(q n i*exp (-(a*Y r' (dst n i)))) ≤
        q n i*∏ j ∈ win n T \ {i}, (1+(-c i j)*q n j) ∧
      q n i*∏ j ∈ win n T \ {i}, (1+(-c i j)*q n j) ≤
        exp ρ*(q n i*exp (-(a*Y r' (dst n i)))) := by
    have p := prod_near (win n T \ {i}) (fun j => c i j*q n j) f4
      (fun j _ => mul_nonneg (hc i j).1 (q_pos n j).le) (fun j hj => by
        exact mul_le_mul (hc i j).2 (q_win sp (mem_sdiff.mp hj).1).1 (q_pos n j).le (by norm_num))
    have e : ∏ j ∈ win n T \ {i}, (1+(-c i j)*q n j) = ∏ j ∈ win n T \ {i}, (1-c i j*q n j) :=
      prod_congr rfl fun j _ => by ring
    rw [e]
    set S := ∑ j ∈ win n T \ {i}, c i j*q n j
    have s := abs_le.mp (hS i hi')
    have q0 := q_pos n i
    have yb : Y r' (dst n i) ≤ 2*exp T' :=
      (Y_anti r ((mem_win hn).mp hi').2.1).trans f2.2
    have yb' := mul_le_mul_of_nonneg_left yb ha.le
    constructor
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ p.1) q0.le
      rw [← exp_add]
      apply exp_le_exp.mpr
      have : 2*(2*(exp T*r'))*S ≤ 2*(2*(exp T*r'))*(a*(2*exp T')+ρ) :=
        mul_le_mul_of_nonneg_left (by linarith [s.2]) (by positivity)
      linarith [s.2]
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left (p.2.trans ?_) q0.le
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith [s.1])
  have low := sum_le_sum fun i hi' => (each i hi').1
  have up := sum_le_sum fun i hi' => (each i hi').2
  rw [← mul_sum,← hM] at low up
  -- the main sum
  have Me : M = 2*∑ m ∈ Ico (lo n T') (hi n), qd r' m*exp (-(a*Y r' m)) := by
    rw [hM,sum_win hn f1.1 f1.2.2,mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_Ico] at hm
    rw [q_dst,q_dst,dst_up n (by omega),dst_down n (by omega) (by omega)]; ring
  have R := riemann r ha f1.2.1
  set Q := ∑ m ∈ Ico (lo n T') (hi n), qd r' m*exp (-(a*Y r' m))
  have Q0 : 0 ≤ Q := sum_nonneg fun m _ => mul_nonneg (qd_pos _ _).le (exp_pos _).le
  have y1 : exp (-(a*Y r' (hi n))) ≤ 1 := exp_le_one_iff.mpr (by
    have := Y_pos r (hi n); have : 0 < a*Y r' (hi n) := by positivity
    linarith)
  have y2 : exp (-ρ) ≤ exp (-(a*Y r' (hi n))) := by
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left f3 ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at this
    linarith
  have y3 : exp (-(a*Y r' (lo n T'))) ≤ ε*a/4 := by
    refine le_trans (exp_le_exp.mpr ?_) (hT₀ T' hT')
    have := mul_le_mul_of_nonneg_left f2.1 ha.le
    linarith
  have qb : exp (a*qd r' (lo n T')) ≤ exp ρ := by
    apply exp_le_exp.mpr
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ha.le) f6
    exact qd_lo hn sp hT
  have aQ1 : a*Q ≤ 1 := R.1.trans (by linarith [exp_pos (-(a*Y r' (lo n T')))])
  have aQ0 : 0 ≤ a*Q := mul_nonneg ha.le Q0
  have aQ2 : exp (-ρ) - ε*a/4 ≤ exp ρ*(a*Q) := by
    refine le_trans ?_ (R.2.trans (mul_le_mul_of_nonneg_right qb aQ0))
    linarith
  rw [Me] at low up
  exact finale ha ea ρ0 ρ1 ρ2 aQ1 aQ0 aQ2 low up

end SignLaws.Long
