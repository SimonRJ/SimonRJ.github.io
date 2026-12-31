import SignLaws.LongWin

/-!
# The choice of the parameters

For large `n` all conditions on the window, the gap and the hook length hold.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Tilt.ExactDegree
open OPAC038.Limit (alpha)

/-- The gap between the leading place and the others. -/
def gapE (n : ℕ) (η : ℝ) : ℕ := ⌈η/rate n⌉₊

theorem gapE_bounds {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    η ≤ rate n*gapE n η ∧ rate n*gapE n η ≤ 2*η := by
  filter_upwards [rate_zero.eventually_le_const hη,eventually_gt_atTop 0] with n h hn
  have r := rate_pos hn
  have a : η/rate n ≤ gapE n η := Nat.le_ceil _
  have b : (gapE n η:ℝ) < η/rate n+1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ r] at a
  have c : rate n*(η/rate n) = η := by field_simp
  constructor
  · linarith
  · have := mul_lt_mul_of_pos_left b r
    rw [mul_add,c,mul_one] at this; linarith

theorem fit {κ η T' : ℝ} (hη : 0 < η) (hηκ : 8*η ≤ κ) {k : ℕ → ℕ}
    (hk : Tendsto (fun n => rate n*k n) atTop (𝓝 κ)) :
    ∀ᶠ n : ℕ in atTop, Fit n (k n) (gapE n η) T' (T'+κ+3) := by
  have κ0 : 0 < κ := by linarith
  filter_upwards [scale_facts (T'+κ+3),gapE_bounds hη,hk.eventually_le_const (show κ < κ+1 by linarith),
    hk.eventually_const_le (show κ/2 < κ by linarith),rate_zero.eventually_le_const one_pos,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 hn
  have r := rate_pos hn
  have E0 : (0:ℝ) < gapE n η := by
    by_contra x
    have := mul_nonpos_of_nonneg_of_nonpos r.le (not_lt.mp x); linarith
  have Ek : (gapE n η:ℝ) < k n := by
    have : rate n*gapE n η < rate n*k n := by linarith
    exact lt_of_mul_lt_mul_left this r.le
  refine ⟨hn,?_,by exact_mod_cast E0,by exact_mod_cast Ek,?_,h1.1,h1.2.2,by linarith⟩
  · have : (0:ℝ) < k n := by linarith
    exact_mod_cast this
  · have a : (lo n (T'+κ+3):ℝ) < (log (sc n) - (T'+κ+3))/rate n - 1/2 + 1 := Int.ceil_lt_add_one _
    have b : (log (sc n) - T')/rate n - 1/2 ≤ lo n T' := Int.le_ceil _
    have c : (log (sc n) - (T'+κ+3))/rate n = (log (sc n) - T')/rate n - (κ+3)/rate n := by
      field_simp; ring
    have d : (k n:ℝ) + 1 ≤ (κ+3)/rate n := by
      rw [le_div_iff₀ r]; linarith
    have : ((lo n (T'+κ+3) + k n : ℤ):ℝ) < (lo n T':ℝ) := by push_cast; linarith
    have : lo n (T'+κ+3) + k n < lo n T' := by exact_mod_cast this
    exact this.le

theorem far_enough {κ η T' : ℝ} (hη : 0 < η) (hκ : 0 < κ) {k : ℕ → ℕ}
    (hk : Tendsto (fun n => rate n*k n) atTop (𝓝 κ)) :
    ∀ᶠ n : ℕ in atTop, 2*(lengthScale n:ℤ) + k n + gapE n η ≤ lo n T' := by
  have l := tendsto_log_atTop.comp sc_top
  filter_upwards [gapE_bounds hη,hk.eventually_le_const (show κ < κ+1 by linarith),
    rate_zero.eventually_le_const one_pos,l.eventually_ge_atTop (T'+κ+1+2*η+5),
    eventually_gt_atTop 0,sc_top.eventually_gt_atTop 0] with n h2 h3 h5 h6 hn sp
  simp only [Function.comp] at h6
  have r := rate_pos hn
  have b : (log (sc n) - T')/rate n - 1/2 ≤ lo n T' := Int.le_ceil _
  have L := (length_bounds n).2
  change (lengthScale n:ℝ) < sc n + 1 at L
  have e : rate n*sc n = 1 := by rw [sc_rate]; field_simp
  have : (2*(lengthScale n:ℝ) + k n + gapE n η) + 1/2 ≤ (log (sc n) - T')/rate n := by
    rw [le_div_iff₀ r]
    have := mul_lt_mul_of_pos_left L r
    rw [mul_add,e] at this
    nlinarith
  have : ((2*(lengthScale n:ℤ) + k n + gapE n η : ℤ):ℝ) ≤ lo n T' := by push_cast; linarith
  exact_mod_cast this

theorem big_gap {κ η c : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hc : 0 < c) {k : ℕ → ℕ}
    (hk : Tendsto (fun n => rate n*k n) atTop (𝓝 κ)) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℤ, 0 < d → d < hi n →
      4*(n:ℝ)^(3/8:ℝ) + 2 + log (2*n) ≤ c*(gapE n η*k n)/d := by
  have a0 := Limit.alpha_pos
  set K := c*(η*(κ/2))/(3*alpha) with hK
  have K0 : 0 < K := by positivity
  have s1 := (log_small 1 (show (0:ℝ) < 1/8 by norm_num)).eventually_le_const
    (show 0 < K/8 by positivity)
  have s2 := (log_small 2 (show (0:ℝ) < 1/2 by norm_num)).eventually_le_const
    (show 0 < K/8 by positivity)
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsc : ∀ᶠ n : ℕ in atTop, sc n ≤ n := by
    have := (tendsto_const_nhds (x:=(1/alpha:ℝ)).div_atTop Limit.grow_sqrt).eventually_le_const one_pos
    filter_upwards [this,eventually_gt_atTop 0] with n h hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    have r : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
    rw [div_le_one r] at h
    calc sc n = √(n:ℝ)*(1/alpha) := by unfold sc; ring
      _ ≤ √(n:ℝ)*√n := mul_le_mul_of_nonneg_left h r.le
      _ = n := Real.mul_self_sqrt np.le
  filter_upwards [s1,s2,l.eventually_ge_atTop 3,hsc,gapE_bounds hη,
    hk.eventually_const_le (show κ/2 < κ by linarith),sc_top.eventually_gt_atTop 1,
    eventually_gt_atTop 0] with n h1 h2 h3 h4 h5 h6 h7 hn d hd hdt
  simp only [Function.comp] at h3
  have r := rate_pos hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have s0 : 0 < sc n := by linarith
  set ℓ := log (n:ℝ)
  have l2 : log (sc n) ≤ ℓ := log_le_log s0 h4
  have l0 : 0 < log (sc n) := log_pos h7
  have d1 : (d:ℝ) ≤ 3*sc n*ℓ := by
    have a : (d:ℝ) ≤ 3*log (sc n)/rate n - 1/2 := by
      unfold hi at hdt
      exact Int.le_floor.mp (by omega)
    have e : 3*log (sc n)/rate n = 3*sc n*log (sc n) := by rw [sc_rate]; field_simp; ring
    rw [e] at a
    have := mul_le_mul_of_nonneg_left l2 (show 0 ≤ 3*sc n by positivity)
    linarith
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have ek : η*sc n*(κ/2*sc n) ≤ gapE n η*k n := by
    have x (y z : ℝ) (h : y ≤ rate n*z) : y*sc n ≤ z := by
      have := mul_le_mul_of_nonneg_right h s0.le
      have e : rate n*z*sc n = z := by rw [sc_rate]; field_simp
      rwa [e] at this
    exact mul_le_mul (x _ _ h5.1) (x _ _ h6) (by positivity) (by positivity)
  have ℓ0 : 0 < ℓ := by linarith
  have main : K*√n/ℓ ≤ c*(gapE n η*k n)/d := by
    calc K*√n/ℓ = c*(η*sc n*(κ/2*sc n))/(3*sc n*ℓ) := by
          rw [hK]; unfold sc; field_simp; ring
      _ ≤ c*(gapE n η*k n)/(3*sc n*ℓ) := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) d0 d1
  refine le_trans ?_ main
  rw [le_div_iff₀ ℓ0]
  rw [rpow_one,div_le_iff₀ (rpow_pos_of_pos np _)] at h1
  rw [rpow_two,div_le_iff₀ (rpow_pos_of_pos np _),← sqrt_eq_rpow] at h2
  have p : (n:ℝ)^(3/8:ℝ)*(n:ℝ)^(1/8:ℝ) = √n := by rw [← rpow_add np,sqrt_eq_rpow]; norm_num
  have x1 : (n:ℝ)^(3/8:ℝ)*ℓ ≤ K/8*√n := by
    calc _ ≤ (n:ℝ)^(3/8:ℝ)*(K/8*(n:ℝ)^(1/8:ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (rpow_pos_of_pos np _).le
      _ = K/8*((n:ℝ)^(3/8:ℝ)*(n:ℝ)^(1/8:ℝ)) := by ring
      _ = _ := by rw [p]
  have x2 : 2 + log (2*(n:ℝ)) ≤ 2*ℓ := by
    rw [log_mul two_ne_zero np.ne']
    have : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith
  have x3 := mul_le_mul_of_nonneg_right x2 ℓ0.le
  have : 0 < K*√n := by positivity
  nlinarith

end SignLaws.Long
