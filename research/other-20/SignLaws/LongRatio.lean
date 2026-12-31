import SignLaws.Line

/-!
# Quotients of partition numbers

For `m` up to `√n (log n)²` the quotient `p(n-m)/p(n)` is close to `exp(-α m/√n)`, uniformly.
For all `m` it is at most a constant times this number.
-/
noncomputable section
open Topology Filter Real Finset
namespace SignLaws.Long
open OPAC038 OPAC038.Limit OPAC038.Singletons OPAC038.Moment SignLaws.Line

/-- The rate of decay. -/
def rate (n : ℕ) : ℝ := alpha/√(n:ℝ)

theorem rate_pos {n : ℕ} (hn : 0 < n) : 0 < rate n := by
  have := alpha_pos
  unfold rate; positivity

theorem uniform_of_seq {P : ℕ → ℕ → Prop} {Q : ℕ → ℕ → Prop} (h0 : ∀ᶠ n in atTop, Q n 0)
    (h : ∀ m : ℕ → ℕ, (∀ᶠ n in atTop, Q n (m n)) → ∀ᶠ n in atTop, P n (m n)) :
    ∀ᶠ n in atTop, ∀ m, Q n m → P n m := by
  classical
  let m : ℕ → ℕ := fun n => if h : ∃ m, Q n m ∧ ¬ P n m then h.choose else 0
  have q : ∀ᶠ n in atTop, Q n (m n) := by
    filter_upwards [h0] with n hn
    by_cases e : ∃ m, Q n m ∧ ¬ P n m
    · simp only [m,dif_pos e]; exact e.choose_spec.1
    · simp only [m,dif_neg e]; exact hn
  filter_upwards [h m q] with n hn k hk
  by_contra bad
  have e : ∃ m, Q n m ∧ ¬ P n m := ⟨k,hk,bad⟩
  simp only [m,dif_pos e] at hn
  exact e.choose_spec.2 hn

theorem log_small (j : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (log (n:ℝ))^j/(n:ℝ)^a) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_rpow_atTop j ha).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

/-- The bound for the shifts. -/
def Near (n m : ℕ) : Prop := (m:ℝ) ≤ √(n:ℝ)*(log (n:ℝ))^2

theorem near_zero (n : ℕ) : Near n 0 := by unfold Near; push_cast; positivity

theorem shift_core {a A R R' R1 R1' d M ℓ G Y : ℝ} (ha : 0 < a) (hA : 0 < A) (hR : 0 < R)
    (hR' : 0 ≤ R') (le : R' ≤ R) (dif : (R-R')*(R+R') = M) (near : M ≤ R*ℓ^2)
    (hd : d ≤ ℓ^2/G) (up1 : R ≤ R1) (up2 : R1' ≤ R'+1/R)
    (u : Y ≤ 2*a*(R-R')+4*A*d) (l : 2*a*(R1-R1')-4*A*d ≤ Y) :
    |-Y + a/R*M| ≤ a*(ℓ^4/R) + 4*A*(ℓ^2/G) + 2*a*(1/R) := by
  have d0 : 0 ≤ R-R' := by linarith
  have ex : 2*a*(R-R') = a/R*M + a*((R-R')^2/R) := by
    rw [← dif]; field_simp; ring
  have le2 : R-R' ≤ ℓ^2 := by
    have : (R-R')*R ≤ ℓ^2*R := by nlinarith
    exact le_of_mul_le_mul_right this hR
  have sq : (R-R')^2/R ≤ ℓ^4/R := by
    apply div_le_div_of_nonneg_right _ hR.le
    calc (R-R')^2 ≤ (ℓ^2)^2 := pow_le_pow_left₀ d0 le2 2
      _ = _ := by ring
  have k1 := mul_le_mul_of_nonneg_left sq ha.le
  have k2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*A by positivity)
  have k3 : 0 ≤ a*((R-R')^2/R) := by positivity
  have k5 : 0 ≤ a*(ℓ^4/R) := by positivity
  have k7 : 0 < 2*a*(1/R) := by positivity
  have k8 := mul_le_mul_of_nonneg_left (show R-R'-1/R ≤ R1-R1' by linarith)
    (show 0 ≤ 2*a by positivity)
  rw [mul_sub] at k8
  rw [abs_le]
  constructor <;> linarith

theorem seq_ratio {m : ℕ → ℕ} (hm : ∀ᶠ n in atTop, Near n (m n)) :
    Tendsto (fun n => (p (n-m n):ℝ)/p n*exp (rate n*m n)) atTop (𝓝 1) := by
  have a := alpha_pos
  obtain ⟨A,n₀,A0,n1,G⟩ := growth
  have small : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      (log_small 2 (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [hm,eventually_gt_atTop 0] with n h hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    have r : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
    rw [← sqrt_eq_rpow,rpow_two,div_le_div_iff₀ np r]
    unfold Near at h
    calc (m n:ℝ)*√n ≤ √(n:ℝ)*(log (n:ℝ))^2*√n := mul_le_mul_of_nonneg_right h r.le
      _ = (log (n:ℝ))^2*(√(n:ℝ)*√n) := by ring
      _ = _ := by rw [Real.mul_self_sqrt np.le]
  have half : ∀ᶠ n in atTop, m n < n ∧ (m n:ℝ) ≤ n/2 := by
    filter_upwards [small.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
      eventually_gt_atTop 0] with n h hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ np] at h
    refine ⟨?_,by linarith⟩
    have : (m n:ℝ) < n := by linarith
    exact_mod_cast this
  have cast : ∀ᶠ n in atTop, ((n-m n:ℕ):ℝ) = n-m n := half.mono fun n h => Nat.cast_sub h.1.le
  have quo : Tendsto (fun n => ((n-m n:ℕ):ℝ)/n) atTop (𝓝 1) := by
    have := small.const_sub 1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [cast,eventually_gt_atTop 0] with n h hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [h]; field_simp
  have top : Tendsto (fun n => n-m n) atTop atTop := by
    have : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const two_pos
    refine tendsto_natCast_atTop_iff (R:=ℝ) |>.mp (tendsto_atTop_mono' _ ?_ this)
    filter_upwards [cast,half] with n h q
    rw [h]; linarith [q.2]
  -- the quotient of the second sums
  have logs : Tendsto (fun n => log (S (n-m n)) - log (S n) + rate n*m n) atTop (𝓝 0) := by
    have e1 := (log_small 4 (show (0:ℝ) < 1/2 by norm_num)).const_mul alpha
    have e2 := (log_small 2 (show (0:ℝ) < 1/4 by norm_num)).const_mul (4*A)
    have e3 : Tendsto (fun n : ℕ => 2*alpha*(1/√(n:ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ)).div_atTop grow_sqrt).const_mul (2*alpha)
    have e := (e1.add e2).add e3
    simp only [mul_zero,add_zero] at e
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ e
    filter_upwards [hm,half,cast,top.eventually_ge_atTop n₀,eventually_gt_atTop 0] with n h1 h2 h3 h4 hn
    obtain ⟨u,l⟩ := G (n-m n) n h4 (Nat.sub_le _ _)
    have np : (1:ℝ) ≤ n := by exact_mod_cast hn
    have n0 : (0:ℝ) < n := by linarith
    have r : 0 < √(n:ℝ) := Real.sqrt_pos.mpr n0
    have gp : 0 < g n := Real.sqrt_pos.mpr r
    have q := Real.sq_sqrt n0.le
    have N0 : (0:ℝ) ≤ ((n-m n:ℕ):ℝ) := Nat.cast_nonneg _
    have q' := Real.sq_sqrt N0
    have r' := Real.sqrt_nonneg ((n-m n:ℕ):ℝ)
    have le : √((n-m n:ℕ):ℝ) ≤ √(n:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le _ _)
    set R := √(n:ℝ)
    set R' := √((n-m n:ℕ):ℝ)
    set M := (m n:ℝ)
    set ℓ := log (n:ℝ)
    have M0 : 0 ≤ M := Nat.cast_nonneg _
    have dif : (R-R')*(R+R') = M := by
      have : (R-R')*(R+R') = R^2-R'^2 := by ring
      rw [this,q,q',h3]; ring
    have le2 : R-R' ≤ ℓ^2 := by
      have : (R-R')*R ≤ ℓ^2*R := by
        refine le_trans ?_ (h1.trans_eq (mul_comm _ _))
        refine le_trans ?_ dif.le; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact le_of_mul_le_mul_right this r
    have gd : g n - g (n-m n) ≤ ℓ^2/g n := by
      have g' := g_nonneg (n-m n)
      rw [le_div_iff₀ gp]
      have gm := g_mono (Nat.sub_le n (m n))
      have e : (g n - g (n-m n))*(g n+g (n-m n)) = R-R' := by
        change _ = √(n:ℝ)-√((n-m n:ℕ):ℝ); rw [← g_sq,← g_sq]; ring
      refine le_trans ?_ (e.trans_le le2)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have p1 : (n:ℝ)^(1/2:ℝ) = R := (sqrt_eq_rpow _).symm
    have p2 : (n:ℝ)^(1/4:ℝ) = g n := by
      unfold g; rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul n0.le]; norm_num
    have p3 : ℓ^(4:ℝ) = ℓ^4 := by exact_mod_cast rpow_natCast ℓ 4
    rw [p1,p2,p3,rpow_two]
    have up1 : R ≤ √((n+1:ℕ):ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have low : R/2 ≤ R' := by
      apply le_of_sq_le_sq _ r'
      rw [div_pow,q,q',h3]; linarith [h2.2]
    have up2 : √((n-m n+1:ℕ):ℝ) ≤ R' + 1/R := by
      rw [Real.sqrt_le_left (by positivity)]
      push_cast
      rw [add_sq,q']
      have : 1 ≤ 2*R'*(1/R) := by
        rw [mul_one_div,le_div_iff₀ r]; linarith
      have : 0 ≤ (1/R)^2 := by positivity
      linarith
    have co := shift_core a A0 r r' le dif h1 gd up1 up2 u l
    have : log ↑(S (n-m n)) - log ↑(S n) + rate n*m n =
        -(log ↑(S n) - log ↑(S (n-m n))) + alpha/R*M := by unfold rate; ring
    change |log ↑(S (n-m n)) - log ↑(S n) + rate n*m n| ≤ _
    rw [this]
    exact co
  have es := (Real.continuous_exp.tendsto 0).comp logs
  rw [exp_zero] at es
  have mr := moment_ratio divisor_limit
  have mr' := mr.comp top
  have b : (alpha^2)⁻¹ ≠ 0 := by positivity
  have all := ((es.mul (mr.div mr' b)).div quo one_ne_zero)
  rw [div_self b,mul_one,div_one] at all
  refine all.congr' ?_
  filter_upwards [half,eventually_gt_atTop 0,top.eventually_gt_atTop 0] with n h hn hN
  have s1 := S_pos (n:=n) hn
  have s2 := S_pos (n:=n-m n) hN
  have p1 := positive_p n
  have p2 := positive_p (n-m n)
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have Np : (0:ℝ) < ((n-m n:ℕ):ℝ) := by exact_mod_cast hN
  simp only [Function.comp,Pi.mul_apply,Pi.div_apply]
  rw [exp_add,exp_sub,exp_log s1,exp_log s2]
  field_simp
  ring

/-- The quotient of the partition numbers for moderate shifts. -/
theorem ratio_sharp {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ m, Near n m →
    |(p (n-m):ℝ)/p n*exp (rate n*m) - 1| < ε := by
  refine uniform_of_seq (Eventually.of_forall near_zero) fun m hm => ?_
  have := seq_ratio hm
  rw [Metric.tendsto_atTop] at this
  obtain ⟨N,h⟩ := this ε hε
  exact eventually_atTop.mpr ⟨N,fun n hn => h n hn⟩

/-- An upper bound for all shifts. -/
theorem ratio_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ n,
    (p (n-m):ℝ) ≤ C*exp (-(rate n*m))*p n := by
  obtain ⟨C,n₀,hC,-,h⟩ := line
  refine ⟨C,hC,eventually_atTop.mpr ⟨n₀,fun n hn m hm => ?_⟩⟩
  have := h n hn (n-m)
  rw [Nat.cast_sub hm] at this
  refine this.trans_eq ?_
  unfold rate
  congr 3
  ring

end SignLaws.Long
