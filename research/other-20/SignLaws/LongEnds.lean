import SignLaws.LongMove

/-!
# The ends of a random partition

The beads far above the middle and the holes far below it behave like independent events:
expectations of products over these places are close to the products of the expectations.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Limit

/-- Expansions of products, compared term by term. -/
theorem expand_near (W : Finset ℕ) (q w : ℕ → ℝ) (ρ : Finset ℕ → ℝ) {K C η : ℝ} (J : ℕ)
    (q0 : ∀ i, 0 ≤ q i) (hK : ∑ i ∈ W, q i ≤ K) (hw : ∀ i, |w i| ≤ 2) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (r0 : ∀ E ⊆ W, 0 ≤ ρ E) (r1 : ∀ E ⊆ W, ρ E ≤ C*∏ i ∈ E, q i)
    (r2 : ∀ E ⊆ W, E.card ≤ J → |ρ E - ∏ i ∈ E, q i| ≤ η*∏ i ∈ E, q i) :
    |∑ E ∈ W.powerset, (∏ i ∈ E, w i)*ρ E - ∏ i ∈ W, (1+w i*q i)| ≤
      η*exp (2*K) + (C+1)/2^J*exp (4*K) := by
  have sums (c : ℝ) (hc : 0 ≤ c) : ∑ E ∈ W.powerset, ∏ i ∈ E, (c*q i) ≤ exp (c*K) := by
    have := prod_add (fun i => c*q i) (fun _ => (1:ℝ)) W
    simp only [prod_const_one,mul_one] at this
    rw [← this]
    refine (prod_le_prod (fun i _ => by have := q0 i; positivity) fun i _ => add_one_le_exp _).trans ?_
    rw [← exp_sum,← mul_sum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hK hc)
  have e : ∏ i ∈ W, (1+w i*q i) = ∑ E ∈ W.powerset, (∏ i ∈ E, w i)*∏ i ∈ E, q i := by
    have := prod_add (fun i => w i*q i) (fun _ => (1:ℝ)) W
    simp only [prod_const_one,mul_one] at this
    rw [prod_congr rfl fun i _ => add_comm 1 (w i*q i),this]
    exact sum_congr rfl fun E _ => prod_mul_distrib
  rw [e,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have t (E : Finset ℕ) (hE : E ∈ W.powerset) :
      |(∏ i ∈ E, w i)*ρ E - (∏ i ∈ E, w i)*∏ i ∈ E, q i| ≤
        η*∏ i ∈ E, (2*q i) + (C+1)/2^J*∏ i ∈ E, (4*q i) := by
    have hE := mem_powerset.mp hE
    have Q0 : 0 ≤ ∏ i ∈ E, q i := prod_nonneg fun i _ => q0 i
    have a : |∏ i ∈ E, w i| ≤ 2^E.card := by
      rw [abs_prod]
      exact (prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hw i).trans_eq (prod_const _)
    rw [← mul_sub,abs_mul,prod_mul_distrib,prod_mul_distrib,prod_const,prod_const]
    by_cases h : E.card ≤ J
    · have := mul_le_mul a (r2 E hE h) (abs_nonneg _) (by positivity)
      have : 0 ≤ (C+1)/2^J*(4^E.card*∏ i ∈ E, q i) := by positivity
      linarith
    · have b : |ρ E - ∏ i ∈ E, q i| ≤ (C+1)*∏ i ∈ E, q i := by
        have x := r0 E hE
        have y := r1 E hE
        rw [abs_le]; constructor <;> nlinarith
      have c := mul_le_mul a b (abs_nonneg _) (by positivity)
      have d : (2:ℝ)^E.card ≤ 4^E.card/2^J := by
        rw [le_div_iff₀ (by positivity),show (4:ℝ) = 2*2 by norm_num,mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      have f := mul_le_mul_of_nonneg_right d (show 0 ≤ (C+1)*∏ i ∈ E, q i by positivity)
      have g : 0 ≤ η*(2^E.card*∏ i ∈ E, q i) := by positivity
      calc _ ≤ _ := c.trans f
        _ = (C+1)/2^J*(4^E.card*∏ i ∈ E, q i) := by ring
        _ ≤ _ := le_add_of_nonneg_left g
  refine (sum_le_sum t).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (sums 2 (by norm_num)) hη)
    (mul_le_mul_of_nonneg_left (sums 4 (by norm_num)) (by positivity))

/-- The scale. -/
def sc (n : ℕ) : ℝ := √(n:ℝ)/alpha

theorem sc_rate (n : ℕ) : rate n = 1/sc n := by unfold rate sc; rw [one_div_div]

theorem sc_top : Tendsto sc atTop atTop := grow_sqrt.atTop_div_const alpha_pos

theorem rate_zero : Tendsto rate atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow_sqrt

/-- The places near the ends. -/
def win (n : ℕ) (T : ℝ) : Finset ℕ := (range (2*n)).filter fun i =>
  log (sc n) - T ≤ rate n*|site n i| ∧ rate n*|site n i| ≤ 3*log (sc n)

theorem tail_geo {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (t : ℝ) (N : ℕ) :
    ∑ j ∈ (range N).filter (fun j : ℕ => t ≤ x*((j:ℝ)+1/2)), exp (-(x*((j:ℝ)+1/2))) ≤
      2*exp (-t)/x := by
  -- compare with a telescoping sum
  have key : ∀ N : ℕ, ∑ j ∈ (range N).filter (fun j : ℕ => t ≤ x*((j:ℝ)+1/2)),
      exp (-(x*((j:ℝ)+1/2))) ≤ 2/x*(exp (-t) - min (exp (-t)) (exp (-(x*((N:ℝ)+1/2))))) := by
    intro N
    induction N with
    | zero =>
      simp only [range_zero,filter_empty,sum_empty]
      have := min_le_left (exp (-t)) (exp (-(x*(((0:ℕ):ℝ)+1/2))))
      have : 0 ≤ exp (-t) - min (exp (-t)) (exp (-(x*(((0:ℕ):ℝ)+1/2)))) := by linarith
      positivity
    | succ N ih =>
      rw [range_succ,filter_insert]
      set u := exp (-(x*((N:ℝ)+1/2))) with hu
      have e : exp (-(x*(((N+1:ℕ):ℝ)+1/2))) = u*exp (-x) := by
        rw [hu,← exp_add]; congr 1; push_cast; ring
      have u0 : 0 < u := exp_pos _
      have ex : exp (-x) ≤ 1 - x/2 := by
        rw [Real.exp_neg]
        have a := add_one_le_exp x
        refine (inv_anti₀ (by linarith) a).trans ?_
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      split_ifs with h
      · rw [sum_insert (by simp)]
        have a : u ≤ exp (-t) := exp_le_exp.mpr (neg_le_neg h)
        have b : u*exp (-x) ≤ exp (-t) := (mul_le_of_le_one_right u0.le (by linarith)).trans a
        rw [e,min_eq_right b]
        rw [min_eq_right a] at ih
        have c : u ≤ 2/x*(u - u*exp (-x)) := by
          have : u*(1-exp (-x)) ≥ u*(x/2) := mul_le_mul_of_nonneg_left (by linarith) u0.le
          calc u = 2/x*(u*(x/2)) := by field_simp; ring
            _ ≤ 2/x*(u - u*exp (-x)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have : 2/x*(exp (-t) - u*exp (-x)) = 2/x*(exp (-t) - u) + 2/x*(u - u*exp (-x)) := by ring
        linarith
      · refine ih.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : min (exp (-t)) (exp (-(x*(((N+1:ℕ):ℝ)+1/2)))) ≤ min (exp (-t)) u := by
          apply min_le_min_left
          rw [e]; exact mul_le_of_le_one_right u0.le (by linarith)
        linarith
  refine (key N).trans ?_
  have : 0 < min (exp (-t)) (exp (-(x*((N:ℝ)+1/2)))) := lt_min (exp_pos _) (exp_pos _)
  calc _ ≤ 2/x*exp (-t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- Sums over the places on both sides. -/
theorem sum_sites (n : ℕ) (P : ℝ → Prop) (f : ℝ → ℝ) :
    ∑ i ∈ (range (2*n)).filter (fun i => P |site n i|), f |site n i| =
      2*∑ j ∈ (range n).filter (fun j : ℕ => P ((j:ℝ)+1/2)), f ((j:ℝ)+1/2) := by
  rw [sum_filter,sum_filter,two_mul n,sum_range_add,two_mul (Finset.sum _ _)]
  congr 1
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have : |site n (n-1-j)| = (j:ℝ)+1/2 := by
      unfold site
      rw [show n-1-j = n-(j+1) by omega,Nat.cast_sub (by omega)]
      push_cast
      rw [abs_of_neg (by have : (0:ℝ) ≤ j := Nat.cast_nonneg _; linarith)]; ring
    rw [this]
  · refine sum_congr rfl fun j hj => ?_
    have : |site n (n+j)| = (j:ℝ)+1/2 := by
      unfold site
      push_cast
      rw [abs_of_pos (by have : (0:ℝ) ≤ j := Nat.cast_nonneg _; linarith)]; ring
    rw [this]

theorem far_sum : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
    ∑ i ∈ (range (2*n)).filter (fun i => log (sc n) - t ≤ rate n*|site n i|), q n i ≤
      4*exp t := by
  filter_upwards [rate_zero.eventually_le_const one_pos,eventually_gt_atTop 0] with n h hn t
  have rp := rate_pos hn
  have sp : 0 < sc n := by have := sc_rate n; rw [this] at rp; exact one_div_pos.mp rp
  have e := sum_sites n (fun x => log (sc n) - t ≤ rate n*x) (fun x => exp (-(rate n*x)))
  unfold q
  rw [e]
  have := tail_geo rp h (log (sc n) - t) n
  have k : exp (-(log (sc n) - t)) = rate n*exp t := by
    rw [show -(log (sc n) - t) = t - log (sc n) by ring,exp_sub,exp_log sp,sc_rate]; ring
  rw [k] at this
  have k2 : 2*(rate n*exp t)/rate n = 2*exp t := by field_simp; ring
  rw [k2] at this
  linarith

end SignLaws.Long
