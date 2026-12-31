import SignLaws.LongCore

/-!
# The probability of having no hook of a given length

If `k/s - log s - log log s` tends to `b`, then the probability that a random partition of `n` has
no hook of length `k` tends to `exp(-e^(-b))`.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical Nat
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons
open OPAC038.Limit (alpha alpha_pos positive_p)

variable {b : ℝ} {k : ℕ → ℕ}

/-- The scale of the length. -/
def EvenScale (k : ℕ → ℕ) (b : ℝ) : Prop :=
  Tendsto (fun n => rate n*k n - log (sc n) - log (log (sc n))) atTop (𝓝 b)

theorem log_sc : Tendsto (fun n => log (sc n)) atTop atTop := tendsto_log_atTop.comp sc_top

/-- The length in units of the scale is asymptotic to `log s`. -/
theorem scale_ratio (hk : EvenScale k b) :
    Tendsto (fun n => rate n*k n/log (sc n)) atTop (𝓝 1) := by
  have a : Tendsto (fun n => log (log (sc n))/log (sc n)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
      have := (isLittleO_log_id_atTop).tendsto_div_nhds_zero
      exact this
    exact this.comp log_sc
  have c := (tendsto_const_nhds (x:=(1:ℝ))).add (a.add (hk.div_atTop log_sc))
  rw [add_zero,add_zero] at c
  refine c.congr' ?_
  filter_upwards [log_sc.eventually_gt_atTop 0] with n hn
  field_simp

theorem scale_top (hk : EvenScale k b) : Tendsto (fun n => rate n*k n) atTop atTop := by
  have := (scale_ratio hk).pos_mul_atTop one_pos log_sc
  refine this.congr' ?_
  filter_upwards [log_sc.eventually_gt_atTop 0] with n hn
  field_simp

theorem k_sc {n : ℕ} (hn : 0 < n) (x : ℝ) : sc n*(rate n*x) = x := by
  have := rate_pos hn
  have e : rate n*sc n = 1 := by
    rw [sc_rate]; apply one_div_mul_cancel
    intro h; rw [sc_rate,h] at this; simp at this
  calc _ = (rate n*sc n)*x := by ring
    _ = x := by rw [e,one_mul]

theorem kX (hk : EvenScale k b) :
    Tendsto (fun n => (k n:ℝ)*exp (-(rate n*k n))) atTop (𝓝 (exp (-b))) := by
  have a := (Real.continuous_exp.tendsto (-b)).comp hk.neg
  have c := (scale_ratio hk).mul a
  rw [one_mul] at c
  refine c.congr' ?_
  filter_upwards [log_sc.eventually_gt_atTop 0,sc_top.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n h1 h2 hn
  simp only [Function.comp]
  have : exp (-(rate n*k n - log (sc n) - log (log (sc n)))) =
      exp (-(rate n*k n))*(sc n*log (sc n)) := by
    rw [show -(rate n*k n - log (sc n) - log (log (sc n))) =
      -(rate n*k n) + (log (sc n) + log (log (sc n))) by ring,exp_add,exp_add,exp_log h2,exp_log h1]
  rw [this]
  calc _ = sc n*(rate n*k n)*exp (-(rate n*k n))*(log (sc n)/log (sc n)) := by ring
    _ = _ := by rw [k_sc hn,div_self h1.ne',mul_one]

theorem near_mult (hk : EvenScale k b) (j : ℕ) : ∀ᶠ n in atTop, Near n (j*k n) := by
  filter_upwards [near_window j,(scale_ratio hk).eventually_le_const (show (1:ℝ) < 3 by norm_num),
    log_sc.eventually_gt_atTop 0,sc_top.eventually_gt_atTop 0,eventually_gt_atTop 0]
    with n h1 h2 h3 h4 hn
  unfold Near
  refine le_trans ?_ h1
  rw [div_le_iff₀ h3] at h2
  push_cast
  have : (k n:ℝ) ≤ 3*sc n*log (sc n) := by
    rw [← k_sc hn (k n:ℝ)]
    have := mul_le_mul_of_nonneg_left h2 h4.le
    linarith
  have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α:=ℝ) j)
  nlinarith [sq_nonneg (j:ℝ)]

theorem sq_small (hk : EvenScale k b) : Tendsto (fun n : ℕ => (n:ℝ)/(k n:ℝ)^2) atTop (𝓝 0) := by
  have a := scale_top hk
  have c : Tendsto (fun n => alpha^2/(rate n*k n)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp a)
  refine c.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have r : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
  have a0 := alpha_pos
  have : (n:ℝ) = √(n:ℝ)^2 := (Real.sq_sqrt np.le).symm
  unfold rate
  conv_rhs => rw [this]
  rw [mul_pow,div_pow]
  by_cases h : (k n:ℝ) = 0
  · rw [h]; simp
  · field_simp; ring

theorem k_top (hk : EvenScale k b) : Tendsto (fun n => (k n:ℝ)) atTop atTop := by
  have := sc_top.atTop_mul_atTop₀ (scale_top hk)
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact k_sc hn _

theorem canc {A K y f : ℝ} (hK : K ≠ 0) : A/K*(K*y)/f = A/f*y := by
  rw [← mul_assoc,div_mul_cancel₀ _ hK]; ring

/-- The mean of the binomial coefficients. -/
def mom (n k j : ℕ) : ℝ := (∑ B ∈ beads n n, ((rem k B).card.choose j : ℝ))/p n

theorem mom_bounds {n k j : ℕ} (hk : 0 < k) (hj1 : 1 ≤ j) (hj : j*k ≤ n) :
    ((k+1-j:ℕ):ℝ)^j/j !*((p (n-j*k):ℝ)/p n) ≤ mom n k j ∧
    mom n k j ≤ ((k:ℝ)+n/k)^j/j !*((p (n-j*k):ℝ)/p n) := by
  have pp := positive_p n
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have cn : ((beads n (n-j*k)).card : ℝ) = p (n-j*k) := by rw [beads_count (Nat.sub_le _ _)]
  have e : mom n k j = (∑ B ∈ beads n (n-j*k), ((k+(rem k B).card).choose j : ℝ))/p n := by
    unfold mom
    congr 1
    exact_mod_cast choose_moment hk hj1 hj
  rw [e,← mul_div_assoc,← mul_div_assoc]
  constructor
  · apply div_le_div_of_nonneg_right _ pp.le
    rw [← cn,mul_comm _ ((beads n (n-j*k)).card : ℝ),← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun B _ => ?_
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j)]
    have a := Nat.pow_sub_le_descFactorial k j
    have c : k.descFactorial j ≤ (k+(rem k B).card).choose j*j ! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose j (Nat.le_add_right _ _))
    exact_mod_cast a.trans c
  · apply div_le_div_of_nonneg_right _ pp.le
    rw [← cn,mul_comm _ ((beads n (n-j*k)).card : ℝ),← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun B hB => ?_
    refine (Nat.choose_le_pow_div j _).trans ?_
    have : ((rem k B).card:ℝ) ≤ n/k := by
      rw [le_div_iff₀' k0]
      exact_mod_cast (rem_bound hB).trans (Nat.sub_le _ _)
    push_cast
    gcongr

/-- The quotient of the partition numbers times the power of the length. -/
theorem pow_ratio (hk : EvenScale k b) (j : ℕ) :
    Tendsto (fun n => (k n:ℝ)^j*((p (n-j*k n):ℝ)/p n)) atTop (𝓝 (exp (-b)^j)) := by
  have a := (seq_ratio (near_mult hk j)).mul ((kX hk).pow j)
  rw [one_mul] at a
  refine a.congr fun n => ?_
  have : exp (rate n*((j*k n:ℕ):ℝ))*exp (-(rate n*k n))^j = 1 := by
    rw [← exp_nat_mul,← exp_add]; push_cast; ring_nf; exact exp_zero
  rw [mul_pow]
  calc _ = (k n:ℝ)^j*((p (n-j*k n):ℝ)/p n)*(exp (rate n*((j*k n:ℕ):ℝ))*exp (-(rate n*k n))^j) := by
        ring
    _ = _ := by rw [this,mul_one]

theorem mom_limit (hk : EvenScale k b) (j : ℕ) :
    Tendsto (fun n => mom n (k n) j) atTop (𝓝 (exp (-b)^j/j !)) := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · refine tendsto_const_nhds.congr fun n => ?_
    unfold mom
    have pp := positive_p n
    simp only [Nat.choose_zero_right,Nat.cast_one,sum_const,nsmul_eq_mul,mul_one]
    rw [beads_count le_rfl,div_self pp.ne']; simp
  have kt := k_top hk
  have main := pow_ratio hk j
  have lowr : Tendsto (fun n => ((k n+1-j:ℕ):ℝ)/k n) atTop (𝓝 1) := by
    have a : Tendsto (fun n => 1+(1-(j:ℝ))/k n) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop kt)
    rw [add_zero] at a
    refine a.congr' ?_
    filter_upwards [kt.eventually_gt_atTop (j:ℝ)] with n h
    have h' : j ≤ k n + 1 := by have : j < k n := by exact_mod_cast h
                                omega
    have : (0:ℝ) < k n := lt_of_le_of_lt (Nat.cast_nonneg _) h
    rw [Nat.cast_sub h']; push_cast; field_simp; ring
  have upr : Tendsto (fun n => ((k n:ℝ)+n/k n)/k n) atTop (𝓝 1) := by
    have a := (tendsto_const_nhds (x:=(1:ℝ))).add (sq_small hk)
    rw [add_zero] at a
    refine a.congr' ?_
    filter_upwards [kt.eventually_gt_atTop 0] with n h
    field_simp; ring
  have lo := ((lowr.pow j).mul main).div_const (j ! : ℝ)
  have up := ((upr.pow j).mul main).div_const (j ! : ℝ)
  rw [one_pow,one_mul] at lo up
  have ok : ∀ᶠ n in atTop, 0 < k n ∧ j*k n ≤ n := by
    filter_upwards [near_mult hk j,near_le,kt.eventually_gt_atTop 0] with n h1 h2 h3
    exact ⟨by exact_mod_cast h3,by exact_mod_cast h1.trans h2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [ok] with n h
    refine le_trans (le_of_eq ?_) (mom_bounds h.1 hj h.2).1
    have : (0:ℝ) < k n := by exact_mod_cast h.1
    have kp : (k n:ℝ)^j ≠ 0 := (pow_pos this j).ne'
    rw [div_pow]; exact canc kp
  · filter_upwards [ok] with n h
    refine (mom_bounds h.1 hj h.2).2.trans (le_of_eq ?_)
    have : (0:ℝ) < k n := by exact_mod_cast h.1
    have kp : (k n:ℝ)^j ≠ 0 := (pow_pos this j).ne'
    rw [div_pow]; exact (canc kp).symm

/-- The bead sets without a hook of length `k`. -/
theorem no_hook (hk : EvenScale k b) :
    Tendsto (fun n => (((beads n n).filter fun B => (rem (k n) B).card = 0).card : ℝ)/p n) atTop
      (𝓝 (exp (-exp (-b)))) := by
  set l := exp (-b)
  have ser : HasSum (fun j : ℕ => (-l)^j/j !) (exp (-l)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ℝ (-l)
  have part := ser.tendsto_sum_nat
  have term := (NormedSpace.expSeries_div_hasSum_exp ℝ l).summable.tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J,h1,h2⟩ := (((tendsto_add_atTop_iff_nat 1).mpr part).eventually
    (Metric.ball_mem_nhds _ (show 0 < ε/4 by positivity)) |>.and
    (((tendsto_add_atTop_iff_nat 1).mpr term).eventually_lt_const (show 0 < ε/4 by positivity))).exists
  have lim : Tendsto (fun n => ∑ j ∈ range (J+1), (-1:ℝ)^j*mom n (k n) j) atTop
      (𝓝 (∑ j ∈ range (J+1), (-l)^j/j !)) := by
    refine tendsto_finset_sum _ fun j _ => ?_
    have := (mom_limit hk j).const_mul ((-1:ℝ)^j)
    rwa [← mul_div_assoc,← mul_pow,neg_one_mul] at this
  have e1 := lim.eventually (Metric.ball_mem_nhds _ (show 0 < ε/4 by positivity))
  have e2 := (mom_limit hk (J+1)).eventually_lt_const h2
  refine eventually_atTop.mp ?_
  filter_upwards [e1,e2] with n a c
  have pp := positive_p n
  have s : |(((beads n n).filter fun B => (rem (k n) B).card = 0).card : ℝ)/p n -
      ∑ j ∈ range (J+1), (-1:ℝ)^j*mom n (k n) j| ≤ mom n (k n) (J+1) := by
    have e : (((beads n n).filter fun B => (rem (k n) B).card = 0).card : ℝ)/p n -
        ∑ j ∈ range (J+1), (-1:ℝ)^j*mom n (k n) j =
        (∑ B ∈ beads n n, ((if (rem (k n) B).card = 0 then (1:ℝ) else 0) -
          ∑ j ∈ range (J+1), (-1:ℝ)^j*((rem (k n) B).card.choose j)))/p n := by
      rw [sum_sub_distrib,sum_boole,sub_div]
      congr 1
      rw [sum_comm,sum_div]
      refine sum_congr rfl fun j _ => ?_
      unfold mom
      rw [← mul_sum]; ring
    rw [e,abs_div,abs_of_pos pp]
    unfold mom
    apply div_le_div_of_nonneg_right _ pp.le
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun B _ => bonferroni _ J)
  simp only [Metric.mem_ball,Real.dist_eq] at h1 a
  rw [Real.dist_eq]
  have s := abs_le.mp s
  have h1 := abs_lt.mp h1
  have a := abs_lt.mp a
  rw [abs_lt]
  constructor <;> linarith [s.1,s.2,h1.1,h1.2,a.1,a.2]

end SignLaws.Long
