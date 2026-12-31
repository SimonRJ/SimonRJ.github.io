import Hopkins.TCPattern

/-!
# The two exterior sums on growing scales

The middle sum vanishes as soon as the width dominates log rank.
The far sum still vanishes exponentially in rank after multiplication
by an arbitrary fixed power of n raised to the rank.
-/
noncomputable section
namespace Hopkins
open Filter Topology

variable {ι : Type*} {l : Filter ι} {r n : ι → ℕ} {m : ι → ℝ}

theorem patternCost_tendsto (hr : Tendsto r l atTop)
    (hm : Tendsto (fun i => m i / Real.log (r i)) l atTop) (C K : ℝ) :
    Tendsto (fun i => patternCost (r i) (m i) C K) l (𝓝 0) := by
  have hr' : Tendsto (fun i => (r i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hr
  have hl : Tendsto (fun i => Real.log (r i)) l atTop := Real.tendsto_log_atTop.comp hr'
  have hbot : Tendsto (fun i => K - Real.log (r i)) l atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (K-b))] with i hi
    linarith only [hi]
  have hx : Tendsto (fun i => (r i : ℝ) * Real.exp (K - m i)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp hbot) (Eventually.of_forall fun i => by positivity) ?_
    filter_upwards [hm.eventually (eventually_ge_atTop 2),
      hl.eventually (eventually_gt_atTop 0), hr'.eventually (eventually_gt_atTop 0)]
      with i hi hi' hi''
    change (r i : ℝ) * Real.exp (K - m i) ≤ Real.exp (K - Real.log (r i))
    rw [← Real.exp_log hi'', ← Real.exp_add, Real.exp_le_exp, Real.log_exp]
    linarith only [(le_div_iff₀ hi').mp hi]
  simpa only [patternCost, Real.exp_zero, sub_self, mul_zero] using
    ((hx.rexp.sub_const 1).const_mul C)

theorem patternCost_small (hr : Tendsto r l atTop)
    (hm : Tendsto (fun i => m i / Real.log (r i)) l atTop) (C K : ℝ) :
    ∀ᶠ i in l, patternCost (r i) (m i) C K ≤ 1 / 16 :=
  (patternCost_tendsto hr hm C K).eventually (ge_mem_nhds (by norm_num))

theorem farPatternCost_cutoff {R N : ℕ} {w C D : ℝ} (hr : 1 ≤ (R : ℝ))
    (hn : 1 ≤ Real.log N)
    (hm : 10 * (|C| + |D| + 18) ≤ w^2 / ((R:ℝ) * Real.log N)) :
    Real.exp (C * R * Real.log N) * farPatternCost R w ≤ Real.exp (-D * R) / 16 := by
  have hr0 : 0 < (R:ℝ) := zero_lt_one.trans_le hr
  have hn0 : 0 < Real.log N := zero_lt_one.trans_le hn
  have hrn : (R:ℝ) ≤ R * Real.log N := le_mul_of_one_le_right hr0.le hn
  have hcut := (le_div_iff₀ (mul_pos hr0 hn0)).mp hm
  have hc := mul_le_mul_of_nonneg_right (le_abs_self C) (mul_pos hr0 hn0).le
  have hd := (mul_le_mul_of_nonneg_right (le_abs_self D) hr0.le).trans
    (mul_le_mul_of_nonneg_left hrn (abs_nonneg D))
  have hp : (2:ℝ)^R ≤ Real.exp (R:ℝ) := by
    have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) he R
  unfold farPatternCost
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  rw [← Real.exp_add, ← Real.exp_add,
    show Real.exp (-D * R) / 16 = Real.exp (-D * R - Real.log 16) by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 16)], Real.exp_le_exp]
  linarith only [hcut, hc, hd, hrn, hr, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

theorem farPatternCost_small (hr : Tendsto r l atTop) (hn : Tendsto n l atTop)
    (hm : Tendsto (fun i => (m i)^2 / ((r i : ℝ) * Real.log (n i))) l atTop) (C D : ℝ) :
    ∀ᶠ i in l, Real.exp (C * r i * Real.log (n i)) * farPatternCost (r i) (m i) ≤
      Real.exp (-D * r i) / 16 := by
  have hr' : Tendsto (fun i => (r i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hr
  have hn' : Tendsto (fun i => Real.log (n i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hr'.eventually (eventually_ge_atTop 1), hn'.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop (10 * (|C| + |D| + 18)))] with i hi hi' hi''
  exact farPatternCost_cutoff hi hi' hi''

end Hopkins
