import AllProbability
import AllEulerBound

/-!
# The size of a random partition stays near its mean

For the geometric law of scale `L` the size of the partition is `α²L²` up to a constant
multiple of `L^(3/2)`, with probability at least one half. The two exponential bounds use the
derivative of the logarithm of the normalising product.
-/
noncomputable section
open Real Finset Filter Topology
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons

/-- The normalising product at the rate `v`. -/
def prodZ (v : ℝ) (N : ℕ) : ℝ := ∏ i : Fin N, (1-exp (-(v*((i.val:ℝ)+1))))

/-- Minus the derivative of the logarithm of the partition function at the rate `v`. -/
def mean (v : ℝ) (N : ℕ) : ℝ :=
  ∑ i : Fin N, ((i.val:ℝ)+1)*exp (-(v*((i.val:ℝ)+1)))/(1-exp (-(v*((i.val:ℝ)+1))))

variable {v s : ℝ} {N L : ℕ}

theorem factor_pos (hv : 0 < v) (i : ℕ) : 0 < 1-exp (-(v*((i:ℝ)+1))) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))

theorem prodZ_pos (hv : 0 < v) (N : ℕ) : 0 < prodZ v N :=
  prod_pos fun i _ => factor_pos hv i.val

theorem Z_eq (L N : ℕ) : Z L N = prodZ (1/L) N := by
  unfold Z prodZ freq part
  refine prod_congr rfl fun i _ => ?_
  push_cast; congr 3; ring

/-- The tangent line of the logarithm of the partition function. -/
theorem ratio_le (hv : 0 < v) (hs : 0 < s) (N : ℕ) :
    prodZ s N ≤ prodZ v N * exp ((s-v)*mean v N) := by
  unfold prodZ mean
  rw [mul_sum,exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun i _ => (factor_pos hs i.val).le) fun i _ => ?_
  have p := factor_pos hv i.val
  set k : ℝ := (i.val:ℝ)+1
  have a := add_one_le_exp (-((s-v)*k))
  have b : 1-exp (-(s*k)) ≤ (1-exp (-(v*k))) + (s-v)*(k*exp (-(v*k))) := by
    have e : exp (-(s*k)) = exp (-(v*k))*exp (-((s-v)*k)) := by rw [← exp_add]; ring_nf
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left a (exp_pos (-(v*k))).le]
  have c := add_one_le_exp ((s-v)*(k*exp (-(v*k))/(1-exp (-(v*k)))))
  refine b.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left c p.le))
  field_simp
  ring

/-- The sum of `k x^k` up to `N`. -/
theorem finite_moment (x : ℝ) (N : ℕ) :
    (1-x)^2*∑ i ∈ range N, ((i:ℝ)+1)*x^(i+1) = x-((N:ℝ)+1)*x^(N+1)+N*x^(N+2) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,mul_add,ih]; push_cast; ring

theorem kernel_upper {y : ℝ} (hy : 0 < y) : exp (-y)/(1-exp (-y))^2 ≤ 1/y^2 := by
  have p : 0 < 1-exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h := Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ y/2)
  have e : (1-exp (-y))^2 = exp (-y)*(2*sinh (y/2))^2 := by
    rw [Real.sinh_eq]
    have a : exp (y/2)*exp (-(y/2)) = 1 := by rw [← exp_add]; simp
    have b : exp (-y) = exp (-(y/2))*exp (-(y/2)) := by rw [← exp_add]; ring_nf
    rw [b]
    linear_combination (-(1:ℝ)-exp (y/2)*exp (-(y/2)) + 2*exp (-(y/2))^2)*a
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  nlinarith

theorem kernel_lower {y : ℝ} (hy : 0 < y) : 1/y^2-1 ≤ exp (-y)/(1-exp (-y))^2 := by
  have p : 0 < 1-exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rcases le_or_gt 1 y with h | h
  · have : 1/y^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    exact (sub_nonpos.mpr this).trans (by positivity)
  have y2 : y^2 < 1 := by nlinarith
  have c : 2*cosh y ≤ 2+y^2+y^4 := by
    have b1 := (abs_le.mp (Real.exp_bound (x:=y) (by rw [abs_of_pos hy]; exact h.le)
      (by norm_num : 0 < 4))).2
    have b2 := (abs_le.mp (Real.exp_bound (x:=-y) (by rw [abs_neg,abs_of_pos hy]; exact h.le)
      (by norm_num : 0 < 4))).2
    rw [abs_neg] at b2
    rw [abs_of_pos hy] at b1 b2
    norm_num [sum_range_succ,Nat.factorial] at b1 b2
    rw [Real.cosh_eq]
    nlinarith [pow_pos hy 4]
  have e : (1-exp (-y))^2 = exp (-y)*(2*cosh y-2) := by
    rw [Real.cosh_eq]
    have a : exp y*exp (-y) = 1 := by rw [← exp_add]; simp
    linear_combination -a
  have f : 2*cosh y-2 ≤ y^2/(1-y^2) := by
    rw [le_div_iff₀ (by linarith)]
    have w := mul_le_mul_of_nonneg_right (by linarith : 2*cosh y-2 ≤ y^2+y^4) (by linarith : 0 ≤ 1-y^2)
    nlinarith [pow_pos hy 6]
  have g : 0 < 2*cosh y-2 := by
    have := pow_pos p 2
    rw [e] at this
    exact pos_of_mul_pos_right this (exp_pos _).le
  rw [e,← div_div,div_self (exp_pos _).ne',show 1/y^2-1 = (1-y^2)/y^2 by field_simp,
    div_le_div_iff₀ (by positivity) g]
  rw [le_div_iff₀ (by linarith)] at f
  linarith

theorem zeta : HasSum (fun i : ℕ => (1:ℝ)/((i:ℝ)+1)^2) (Limit.alpha^2) := by
  have : Limit.alpha^2 = π^2/6 := by
    rw [Limit.alpha,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  rw [this]
  simpa only [Nat.cast_add,Nat.cast_one,sum_range_one,Nat.cast_zero,
    zero_pow (by decide : 2 ≠ 0),div_zero,sub_zero] using
    (hasSum_nat_add_iff' (f:=fun i : ℕ => (1:ℝ)/(i:ℝ)^2) 1).mpr hasSum_zeta_two

/-- The mean as a series over the powers. -/
theorem mean_series (hv : 0 < v) (N : ℕ) :
    HasSum (fun j : ℕ => ∑ i ∈ range N, ((i:ℝ)+1)*exp (-(v*((j:ℝ)+1)))^(i+1)) (mean v N) := by
  unfold mean
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)+1)*exp (-(v*((i:ℝ)+1)))/(1-exp (-(v*((i:ℝ)+1)))))]
  refine hasSum_sum fun i _ => ?_
  have lt : exp (-(v*((i:ℝ)+1))) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have g := (hasSum_geometric_of_lt_one (exp_pos _).le lt).mul_left
    (((i:ℝ)+1)*exp (-(v*((i:ℝ)+1))))
  rw [← div_eq_mul_inv] at g
  refine g.congr_fun ?_ |> id
  intro j
  rw [mul_assoc,← pow_succ',← exp_nat_mul,← exp_nat_mul]
  congr 2
  push_cast; ring

theorem mean_upper (hv : 0 < v) (N : ℕ) : mean v N ≤ Limit.alpha^2/v^2 := by
  refine hasSum_le (fun j => ?_) (mean_series hv N) (zeta.div_const (v^2))
  have y : 0 < v*((j:ℝ)+1) := by positivity
  have x1 : exp (-(v*((j:ℝ)+1))) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr y)
  have x0 := exp_pos (-(v*((j:ℝ)+1)))
  have k := kernel_upper y
  rw [div_div,← mul_pow,mul_comm _ v]
  refine le_trans ?_ k
  rw [le_div_iff₀ (pow_pos (sub_pos.mpr x1) 2),mul_comm,finite_moment]
  have : (N:ℝ)*exp (-(v*((j:ℝ)+1)))^(N+2) ≤ ((N:ℝ)+1)*exp (-(v*((j:ℝ)+1)))^(N+1) := by
    have a := pow_le_pow_of_le_one x0.le x1.le (by omega : N+1 ≤ N+2)
    have b := pow_pos x0 (N+1)
    nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) N)]
  linarith

theorem zeta_tail {J : ℕ} (hJ : 0 < J) :
    Limit.alpha^2-1/J ≤ ∑ j ∈ range J, (1:ℝ)/((j:ℝ)+1)^2 := by
  have z := (hasSum_nat_add_iff' J).mpr zeta
  have t : HasSum (fun i : ℕ => (1:ℝ)/((i:ℝ)+J)-1/((i:ℝ)+J+1)) (1/J) := by
    have b : Tendsto (fun i : ℕ => (1:ℝ)/((i:ℝ)+J)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by
      have : (0:ℝ) < (i:ℝ)+J := by positivity
      exact sub_nonneg.mpr (one_div_le_one_div_of_le this (by linarith)))]
    have g (n : ℕ) : ∑ i ∈ range n, ((1:ℝ)/((i:ℝ)+J)-1/((i:ℝ)+J+1)) =
        1/J-1/((n:ℝ)+J) := by
      have := sum_range_sub' (fun i : ℕ => (1:ℝ)/((i:ℝ)+J)) n
      simp only [Nat.cast_zero,zero_add,Nat.cast_succ] at this
      rw [← this]
      exact sum_congr rfl fun i _ => by rw [add_right_comm]
    simp_rw [g]
    simpa using b.const_sub ((1:ℝ)/J)
  have := hasSum_le (fun i => ?_) z t
  · linarith
  have p : (0:ℝ) < (i:ℝ)+J := by positivity
  push_cast
  rw [div_sub_div _ _ p.ne' (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem mean_lower (hv : 0 < v) (N : ℕ) {ζ : ℝ} (hz : ((N:ℝ)+1)*exp (-(v*N)) ≤ ζ) (h1 : ζ ≤ 1) :
    (1-ζ)*(Limit.alpha^2/v^2-2/v-1) ≤ mean v N := by
  let J := ⌈1/v⌉₊
  have J0 : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have J1 : 1/v ≤ J := Nat.le_ceil _
  have J2 : (J:ℝ) ≤ 1/v+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have Jr : (0:ℝ) < J := by exact_mod_cast J0
  have part (j : ℕ) : (1-ζ)*(1/(v^2*((j:ℝ)+1)^2)-1) ≤
      ∑ i ∈ range N, ((i:ℝ)+1)*exp (-(v*((j:ℝ)+1)))^(i+1) := by
    have y : 0 < v*((j:ℝ)+1) := by positivity
    have x1 : exp (-(v*((j:ℝ)+1))) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr y)
    have x0 := exp_pos (-(v*((j:ℝ)+1)))
    have k := mul_le_mul_of_nonneg_left (kernel_lower y) (sub_nonneg.mpr h1)
    rw [mul_pow] at k
    refine k.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (pow_pos (sub_pos.mpr x1) 2),
      mul_comm (∑ i ∈ range N, _),finite_moment]
    have a : exp (-(v*((j:ℝ)+1)))^N ≤ exp (-(v*N)) := by
      rw [← exp_nat_mul,exp_le_exp]
      nlinarith [mul_nonneg (mul_nonneg hv.le (Nat.cast_nonneg (α:=ℝ) N)) (Nat.cast_nonneg (α:=ℝ) j)]
    have b : ((N:ℝ)+1)*exp (-(v*((j:ℝ)+1)))^N ≤ ζ :=
      (mul_le_mul_of_nonneg_left a (by positivity)).trans hz
    have c := mul_le_mul_of_nonneg_left b x0.le
    have d : 0 ≤ (N:ℝ)*exp (-(v*((j:ℝ)+1)))^(N+2) := by positivity
    rw [pow_succ']
    nlinarith
  have s1 := sum_le_hasSum (range J) (fun j _ => sum_nonneg fun i _ => by positivity)
    (mean_series hv N)
  refine le_trans ?_ ((sum_le_sum fun j _ => part j).trans s1)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h1)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have e : ∑ j ∈ range J, 1/(v^2*((j:ℝ)+1)^2) = (∑ j ∈ range J, (1:ℝ)/((j:ℝ)+1)^2)/v^2 := by
    rw [sum_div]; refine sum_congr rfl fun j _ => ?_
    rw [div_div,mul_comm]
  rw [e]
  have t := div_le_div_of_nonneg_right (zeta_tail J0) (sq_nonneg v)
  have w : 1/(J:ℝ)/v^2 ≤ 1/v := by
    rw [div_div,div_le_div_iff₀ (by positivity) hv,one_mul,one_mul]
    rw [div_le_iff₀ hv] at J1
    nlinarith
  rw [sub_div] at t
  have : 2/v = 1/v+1/v := by ring
  linarith

end SignLaws.Colours
