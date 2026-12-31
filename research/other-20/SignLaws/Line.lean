import SignLaws.DivisorRate
import SignLaws.BarrierStep
import FixedPointLimit

/-!
# A supporting line for the logarithm of the partition numbers

For all large `n` and all `N` we have `p(N) ≤ C exp(α (N-n)/√n) p(n)`, where
`α = π/√6`. The quotient `v` of the first and the second sums of the
partition numbers satisfies a contracting recursion, which locates it at
`α/√n` with an error of the order `n^(-3/4)`.
-/
noncomputable section
open Topology Filter Real Finset
namespace SignLaws.Line
open OPAC038 OPAC038.Limit OPAC038.Singletons OPAC038.Moment

def v (n : ℕ) : ℝ := (cum n:ℝ) / S n
def h (n : ℕ) : ℝ := √√(n+1:ℝ)

theorem h_one (n : ℕ) : 1 ≤ h n := by
  unfold h
  rw [Real.one_le_sqrt,Real.one_le_sqrt]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem h_sq (n : ℕ) : h n^2 = √(n+1:ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem h_four (n : ℕ) : h n^4 = n+1 := by
  rw [show 4 = 2*2 by rfl,pow_mul,h_sq,Real.sq_sqrt (by positivity)]

theorem h_mono {m n : ℕ} (hm : m ≤ n) : h m ≤ h n := by
  unfold h
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by have : (m:ℝ) ≤ n := by exact_mod_cast hm
                                                 linarith))

theorem h_top : Tendsto h atTop atTop := by
  unfold h
  have t : Tendsto Real.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b^2)] with x hx
    exact Real.le_sqrt_of_sq_le hx
  exact t.comp (t.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

theorem S_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (S n:ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one,S_step,Nat.cast_add]
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (positive_cum _)

theorem v_pos {n : ℕ} (hn : 1 ≤ n) : 0 < v n := div_pos (positive_cum n) (S_pos hn)

theorem step_v : ∃ K : ℝ, 0 < K ∧ ∀ n, 1 ≤ n →
    v n/(1+v n) + alpha^2/h n^4 - K*v n/h n^3 ≤ v (n+1) ∧
    v (n+1) ≤ v n/(1+v n) + alpha^2/h n^4 + K*v n/h n^3 := by
  obtain ⟨K,K0,hK⟩ := euler_near
  refine ⟨K,K0,fun n hn => ?_⟩
  have s := S_pos hn
  have s' := S_pos (show 1 ≤ n+1 by omega)
  have c := positive_cum n
  have e1 : (S (n+1):ℝ) = S n + cum n := by rw [S_step,Nat.cast_add]
  have e2 : (cum (n+1):ℝ) = p (n+1) + cum n := by rw [cum_step,Nat.cast_add]
  have h0 : 0 < h n := by linarith [h_one n]
  have h4 := h_four n
  have a : v n/(1+v n) = cum n/S (n+1) := by
    rw [e1]; unfold v; field_simp
  have b : v (n+1) = v n/(1+v n) + p (n+1)/S (n+1) := by
    rw [a]; unfold v; rw [e2,← add_div,add_comm]
  have k := hK n
  change |_| ≤ K*h n*cum n at k
  have d : |(p (n+1):ℝ)/S (n+1) - alpha^2/h n^4| ≤ K*v n/h n^3 := by
    have : (p (n+1):ℝ)/S (n+1) - alpha^2/h n^4 =
        ((n+1:ℝ)*p (n+1) - alpha^2*S (n+1))/(h n^4*S (n+1)) := by
      rw [← h4]; field_simp; ring
    rw [this,abs_div,abs_of_pos (show 0 < h n^4*S (n+1) by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have x : v n * S n = cum n := by unfold v; field_simp
    have y : v n * S (n+1) ≥ cum n := by
      rw [e1,mul_add,x]
      have := mul_pos (v_pos hn) c
      linarith
    calc _ ≤ K*h n*cum n*h n^3 := mul_le_mul_of_nonneg_right k (by positivity)
      _ ≤ K*h n*(v n*S (n+1))*h n^3 := by gcongr
      _ = _ := by ring
  rw [b]
  obtain ⟨x,y⟩ := abs_le.mp d
  constructor <;> linarith

theorem v_limit : Tendsto (fun n => h n^2 * v n) atTop (𝓝 alpha) := by
  have a := alpha_pos
  have l1 := cumulative_law
  have l2 := moment_ratio divisor_limit
  unfold CumLaw at l1
  have l3 : Tendsto (fun n : ℕ => √(n+1:ℝ)/√(n:ℝ)) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    have := (Real.continuous_sqrt.tendsto _).comp this
    rw [Real.sqrt_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    rw [Function.comp_apply,← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  have := l3.mul ((l1.inv₀ a.ne').mul (l2.inv₀ (by positivity)))
  rw [inv_inv,show 1*(alpha⁻¹*alpha^2) = alpha by field_simp; ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have q : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
  have c := positive_cum n
  have p0 := positive_p n
  have s := S_pos hn
  rw [h_sq]
  unfold v
  have : √(n:ℝ)*√(n:ℝ) = n := Real.mul_self_sqrt np.le
  field_simp
  linear_combination (-(√(n+1:ℝ) * cum n * S n * p n)) * this

/-- The location of `v` with an error term. -/
theorem barrier : ∃ (A : ℝ) (n₀ : ℕ), 0 < A ∧ 1 ≤ n₀ ∧ A ≤ alpha * h n₀ ∧ ∀ n ≥ n₀,
    alpha/h n^2 - A/h n^3 ≤ v n ∧ v n ≤ alpha/h n^2 + A/h n^3 := by
  obtain ⟨K,K0,hK⟩ := step_v
  have a := alpha_pos
  have ev : ∀ᶠ n in atTop, v n ≤ 2*alpha/h n^2 := by
    filter_upwards [v_limit.eventually_le_const (show alpha < 2*alpha by linarith)] with n hn
    rw [le_div_iff₀ (by have := h_one n; positivity)]
    linarith
  obtain ⟨n₀,H⟩ := eventually_atTop.mp ((ev.and (h_top.eventually_ge_atTop
    ((4*K+1+8*alpha^2)/alpha + 4*alpha + 4/alpha + 1))).and (eventually_ge_atTop 1))
  have H0 := (H n₀ le_rfl).1.2
  refine ⟨alpha*h n₀,n₀,by have := h_one n₀; positivity,(H n₀ le_rfl).2,le_rfl,?_⟩
  set A := alpha*h n₀ with hA
  have A1 : 4*K+1+8*alpha^2 ≤ A := by
    have : (4*K+1+8*alpha^2)/alpha ≤ h n₀ := by
      have : 0 < 4/alpha := by positivity
      linarith
    rw [div_le_iff₀ a] at this
    linarith
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h0 : 0 < h n₀ := by linarith [h_one n₀]
    have e : A/h n₀^3 = alpha/h n₀^2 := by rw [hA]; field_simp; ring
    rw [e]
    constructor
    · rw [sub_self]; exact (v_pos (H n₀ le_rfl).2).le
    · have := (H n₀ le_rfl).1.1
      have e' : 2*alpha/h n₀^2 = alpha/h n₀^2 + alpha/h n₀^2 := by ring
      linarith
  | succ n hn ih =>
    obtain ⟨lo,up⟩ := hK n (by have := (H n₀ le_rfl).2; omega)
    have big := (H n hn).1.2
    have vp := v_pos (n:=n) (by have := (H n₀ le_rfl).2; omega)
    have v2 := (H n hn).1.1
    have Ah : A ≤ alpha*h n := by rw [hA]; exact mul_le_mul_of_nonneg_left (h_mono hn) a.le
    have g1 := h_one n
    have g4 := h_four n
    have g4' := h_four (n+1)
    push_cast at g4'
    have m := h_mono (show n ≤ n+1 by omega)
    generalize h n = x at *
    generalize h (n+1) = y at *
    generalize v n = w at *
    have x0 : 0 < x := by linarith
    have y0 : 0 < y := by linarith
    have xa : 4/alpha ≤ x := by
      have : 0 < (4*K+1+8*alpha^2)/alpha := by positivity
      linarith
    have xb : 4*alpha ≤ x := by
      have : 0 < (4*K+1+8*alpha^2)/alpha := by positivity
      have : 0 < 4/alpha := by positivity
      linarith
    -- work with `u = 1/x`
    obtain ⟨u,hu⟩ : ∃ u, u = 1/x := ⟨_,rfl⟩
    have u0 : 0 < u := by rw [hu]; positivity
    have ux : u*x = 1 := by rw [hu]; field_simp
    have u1 : u ≤ 1 := by rw [hu,div_le_one x0]; exact g1
    have r2 : alpha/x^2 = alpha*u^2 := by rw [hu]; field_simp
    have r3 (B : ℝ) : B/x^3 = B*u^3 := by rw [hu]; field_simp
    have r4 : alpha^2/x^4 = alpha^2*u^4 := by rw [hu]; field_simp
    have r2' : 2*alpha/x^2 = 2*alpha*u^2 := by rw [hu]; field_simp
    -- the shift of the index
    have sh : x^4*(1+u^4) = y^4 := by
      have : (u*x)^4 = 1 := by rw [ux,one_pow]
      have e : x^4*(1+u^4) = x^4 + (u*x)^4 := by ring
      rw [e,this,g4,g4']
    obtain ⟨q1,q2,q3⟩ := shift_two u0 y0 ux m sh u1
    have t2 : alpha/y^2 = alpha*(1/y^2) := by ring
    have t3 : A/y^3 = A*(1/y^3) := by ring
    have Au : A*u ≤ alpha := by
      calc A*u ≤ alpha*x*u := mul_le_mul_of_nonneg_right Ah u0.le
        _ = alpha*(u*x) := by ring
        _ = alpha := by rw [ux,mul_one]
    rw [r2,r3] at ih
    rw [r4,r3] at lo up
    rw [r2'] at v2
    rw [t2,t3]
    have xx : 4*alpha*u ≤ 1 := by
      calc 4*alpha*u ≤ x*u := mul_le_mul_of_nonneg_right xb u0.le
        _ = 1 := by rw [mul_comm]; exact ux
    have xx' : 4*u ≤ alpha := by
      have : 4/alpha*u ≤ 1 := by
        calc 4/alpha*u ≤ x*u := mul_le_mul_of_nonneg_right xa u0.le
          _ = 1 := by rw [mul_comm]; exact ux
      rw [div_mul_eq_mul_div,div_le_one a] at this
      exact this
    exact barrier_step a K0 u0 u1 A1 Au xx xx' vp lo up v2 ih.1 ih.2 q1 q2 q3

/-! ### The supporting line -/

def g (n : ℕ) : ℝ := √√(n:ℝ)

theorem g_sq (n : ℕ) : g n^2 = √(n:ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
theorem g_nonneg (n : ℕ) : 0 ≤ g n := Real.sqrt_nonneg _
theorem g_mono {m n : ℕ} (hm : m ≤ n) : g m ≤ g n :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast hm))
theorem h_eq (n : ℕ) : h n = g (n+1) := by unfold h g; push_cast; rfl

theorem root_step (n : ℕ) : 1/√((n+1:ℕ):ℝ) ≤ 2*(√((n+1:ℕ):ℝ)-√(n:ℝ)) ∧
    2*(√((n+2:ℕ):ℝ)-√((n+1:ℕ):ℝ)) ≤ 1/√((n+1:ℕ):ℝ) := by
  have a := Real.sq_sqrt (show (0:ℝ) ≤ n from Nat.cast_nonneg _)
  have b := Real.sq_sqrt (show (0:ℝ) ≤ ((n+1:ℕ):ℝ) from Nat.cast_nonneg _)
  have c := Real.sq_sqrt (show (0:ℝ) ≤ ((n+2:ℕ):ℝ) from Nat.cast_nonneg _)
  have p : 0 < √((n+1:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
  push_cast at *
  constructor
  · rw [div_le_iff₀ p]; nlinarith [sq_nonneg (√(n+1:ℝ)-√(n:ℝ))]
  · rw [le_div_iff₀ p]; nlinarith [sq_nonneg (√(n+2:ℝ)-√(n+1:ℝ))]

theorem quart_step (n : ℕ) : 1/g (n+1)^3 ≤ 4*(g (n+1)-g n) := by
  have a : g n^4 = n := by
    rw [show 4 = 2*2 by rfl,pow_mul,g_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  have b : g (n+1)^4 = n+1 := by rw [← h_eq,h_four]
  have m := g_mono (show n ≤ n+1 by omega)
  have y0 := g_nonneg n
  have x0 : 0 < g (n+1) := by rw [← h_eq]; linarith [h_one n]
  generalize g (n+1) = x at *
  generalize g n = y at *
  rw [div_le_iff₀ (by positivity)]
  have e : 1 = (x-y)*((x+y)*(x^2+y^2)) := by linarith [show (x-y)*((x+y)*(x^2+y^2)) = x^4-y^4 by ring]
  have f : (x+y)*(x^2+y^2) ≤ (x+x)*(x^2+x^2) := by gcongr
  calc 1 = (x-y)*((x+y)*(x^2+y^2)) := e
    _ ≤ (x-y)*((x+x)*(x^2+x^2)) := mul_le_mul_of_nonneg_left f (by linarith)
    _ = _ := by ring

/-- Bounds for the growth of the second sums. -/
theorem growth : ∃ (A : ℝ) (n₀ : ℕ), 0 < A ∧ 1 ≤ n₀ ∧ ∀ m n, n₀ ≤ m → m ≤ n →
    log (S n) - log (S m) ≤ 2*alpha*(√(n:ℝ)-√(m:ℝ)) + 4*A*(g n-g m) ∧
    2*alpha*(√((n+1:ℕ):ℝ)-√((m+1:ℕ):ℝ)) - 4*A*(g n-g m) ≤ log (S n) - log (S m) := by
  obtain ⟨A,n₀,A0,n1,Ah,H⟩ := barrier
  have a := alpha_pos
  refine ⟨A+4*alpha^2,n₀,by positivity,n1,fun m n hm hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨lo,up⟩ := H n (hm.trans hn)
    have s := S_pos (n1.trans (hm.trans hn))
    have vp := v_pos (n1.trans (hm.trans hn))
    have e : log (S (n+1)) - log (S n) = log (1+v n) := by
      have : (S (n+1):ℝ) = S n * (1+v n) := by
        rw [S_step,Nat.cast_add]; unfold v; field_simp
      rw [this,log_mul s.ne' (by linarith)]; ring
    have l1 : log (1+v n) ≤ v n := by
      have := log_le_sub_one_of_pos (show 0 < 1+v n by linarith); linarith
    have l2 : v n - v n^2 ≤ log (1+v n) := by
      have := one_sub_inv_le_log_of_pos (show 0 < 1+v n by linarith)
      have q := (frac_bounds vp).1
      have : 1-(1+v n)⁻¹ = v n/(1+v n) := by field_simp
      linarith
    have ho := h_one n
    have hp : 0 < h n := by linarith
    have A2 : A/h n^3 ≤ alpha/h n^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := Ah.trans (mul_le_mul_of_nonneg_left (h_mono (hm.trans hn)) a.le)
      calc A*h n^2 ≤ alpha*h n*h n^2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    have sq : v n^2 ≤ 4*alpha^2/h n^3 := by
      have : v n ≤ 2*alpha/h n^2 := by
        have : 2*alpha/h n^2 = alpha/h n^2+alpha/h n^2 := by ring
        linarith
      calc v n^2 ≤ (2*alpha/h n^2)^2 := pow_le_pow_left₀ vp.le this 2
        _ = 4*alpha^2/h n^4 := by rw [div_pow]; ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ ho (by norm_num))
    obtain ⟨r1,r2⟩ := root_step n
    have q := quart_step n
    rw [← h_eq] at q
    have hr : h n^2 = √((n+1:ℕ):ℝ) := by rw [h_sq]; push_cast; rfl
    rw [← hr] at r1 r2
    have t1 : alpha/h n^2 = alpha*(1/h n^2) := by ring
    have t2 (B : ℝ) : B/h n^3 = B*(1/h n^3) := by ring
    rw [t1,t2] at lo up
    rw [t2] at sq
    have m1 := mul_le_mul_of_nonneg_left r1 a.le
    have m2 := mul_le_mul_of_nonneg_left r2 a.le
    have m3 := mul_le_mul_of_nonneg_left q (show 0 ≤ A+4*alpha^2 by positivity)
    have m4 : 0 ≤ 4*alpha^2*(1/h n^3) := by positivity
    rw [hr] at m1 m2
    rw [h_eq] at *
    constructor
    · nlinarith [ih.1]
    · have : ((n+1+1:ℕ):ℝ) = ((n+2:ℕ):ℝ) := by push_cast; ring
      rw [this]
      nlinarith [ih.2]

theorem square_bound {a b x r : ℝ} (ha : 0 < a) (_ : 0 < r) :
    b*(x/r) - a*(x/r)^2 ≤ b^2/a := by
  rw [le_div_iff₀ ha]
  nlinarith [sq_nonneg (a*(x/r)-b/2),sq_nonneg b]

theorem count_near : ∃ (c : ℝ) (n₁ : ℕ), 0 < c ∧ 1 ≤ n₁ ∧ ∀ n ≥ n₁,
    (S n:ℝ) ≤ c*(n*p n) ∧ n*(p n:ℝ) ≤ c*S n := by
  have a := alpha_pos
  have l := moment_ratio divisor_limit
  have b : 0 < (alpha^2)⁻¹ := by positivity
  obtain ⟨n₁,H⟩ := eventually_atTop.mp (((l.eventually_le_const
    (show (alpha^2)⁻¹ < 2*(alpha^2)⁻¹ by linarith)).and (l.eventually_const_le
    (show (alpha^2)⁻¹/2 < (alpha^2)⁻¹ by linarith))).and (eventually_ge_atTop 1))
  refine ⟨2*(alpha^2)⁻¹+2*alpha^2,n₁,by positivity,(H n₁ le_rfl).2,fun n hn => ?_⟩
  obtain ⟨⟨u,w⟩,o⟩ := H n hn
  have np : 0 < (n:ℝ)*p n := mul_pos (by exact_mod_cast o) (positive_p n)
  have sp := S_pos o
  rw [div_le_iff₀ np] at u
  rw [le_div_iff₀ np] at w
  constructor
  · nlinarith [mul_pos (show 0 < alpha^2 by positivity) np]
  · have : (alpha^2)⁻¹*alpha^2 = 1 := by field_simp
    have q := mul_le_mul_of_nonneg_left w (show 0 ≤ 2*alpha^2 by positivity)
    have e : 2*alpha^2*((alpha^2)⁻¹/2*(n*p n)) = ((alpha^2)⁻¹*alpha^2)*(n*p n) := by ring
    rw [e,this,one_mul] at q
    nlinarith [mul_pos b sp]

theorem root_id {a r R : ℝ} (hr : 0 < r) :
    2*a*(R-r) = a*(R^2-r^2)/r - a*((R-r)^2/r) := by
  field_simp; ring

theorem second_line : ∃ (B : ℝ) (m : ℕ), 0 ≤ B ∧ 1 ≤ m ∧ ∀ n ≥ m, ∀ N ≥ m,
    log (S N) - log (S n) ≤ alpha*((N:ℝ)-n)/√(n:ℝ) + B
      - alpha/2*((√(N:ℝ)-√(n:ℝ))^2/√(n:ℝ)) := by
  obtain ⟨A,n₀,A0,n1,G⟩ := growth
  have a := alpha_pos
  refine ⟨2*alpha + (4*A)^2/(alpha/2),n₀,by positivity,n1,fun n hn N hN => ?_⟩
  have np : (0:ℝ) < n := by exact_mod_cast n1.trans hn
  have Np : (0:ℝ) < N := by exact_mod_cast n1.trans hN
  have r0 : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
  have g0 : 0 < g n := Real.sqrt_pos.mpr r0
  have G0 := g_nonneg N
  have ex := root_id (a:=alpha) (R:=√(N:ℝ)) r0
  rw [Real.sq_sqrt np.le,Real.sq_sqrt Np.le] at ex
  have dg : √(N:ℝ)-√(n:ℝ) = (g N-g n)*(g N+g n) := by rw [← g_sq,← g_sq]; ring
  have x1 : √(n:ℝ) ≤ √((n+1:ℕ):ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have x2 : √((N+1:ℕ):ℝ) ≤ √(N:ℝ)+1 := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast; nlinarith [Real.sq_sqrt Np.le,Real.sqrt_nonneg (N:ℝ)]
  have two : (√(N:ℝ)-√(n:ℝ))^2/√(n:ℝ) = ((√(N:ℝ)-√(n:ℝ))/g n)^2 := by rw [div_pow,g_sq]
  rw [two] at ex ⊢
  have case1 := fun h => (G n N hn h).1
  have case2 := fun h => (G N n hN h).2
  generalize alpha*((N:ℝ)-n)/√(n:ℝ) = X at *
  generalize hY : log (S N) - log (S n) = Y at *
  generalize hd : √(N:ℝ)-√(n:ℝ) = d at *
  have A4 : 0 ≤ 4*A := by positivity
  have s1 := square_bound (b:=4*A) (x:=d) (show 0 < alpha/2 by positivity) g0
  have s2 := square_bound (b:=4*A) (x:=-d) (show 0 < alpha/2 by positivity) g0
  have e : (-d/g n)^2 = (d/g n)^2 := by rw [neg_div,neg_sq]
  rw [e] at s2
  generalize (4*A)^2/(alpha/2) = B at *
  rcases le_total n N with hnN|hnN
  · have q := case1 hnN
    have gm := g_mono hnN
    have : g N-g n ≤ d/g n := by
      rw [le_div_iff₀ g0,dg]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this A4
    linarith
  · have q := case2 hnN
    have gm := g_mono hnN
    have : g n-g N ≤ (-d)/g n := by
      rw [le_div_iff₀ g0,dg]
      have : -((g N-g n)*(g N+g n)) = (g n-g N)*(g N+g n) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this A4
    have x3 : -d-1 ≤ √((n+1:ℕ):ℝ)-√((N+1:ℕ):ℝ) := by linarith
    have x4 := mul_le_mul_of_nonneg_left x3 (show 0 ≤ 2*alpha by positivity)
    linarith

theorem small_quotient {a r R : ℝ} (ha : 0 < a) (hr : 0 < r) (hR : 1 ≤ R) :
    r^2*exp (-(a/2*((R-r)^2/r))) ≤ (4+128/a^2)*R^2 := by
  have R1 : 1 ≤ R^2 := one_le_pow₀ hR
  have pos : 0 < 128/a^2 := by positivity
  rcases le_total r (2*R) with q|q
  · have : exp (-(a/2*((R-r)^2/r))) ≤ 1 := exp_le_one_iff.mpr (by
      have : 0 ≤ a/2*((R-r)^2/r) := by positivity
      linarith)
    calc _ ≤ r^2*1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ (2*R)^2 := by rw [mul_one]; exact pow_le_pow_left₀ hr.le q 2
      _ ≤ _ := by nlinarith
  · have : r/4 ≤ (R-r)^2/r := by
      rw [le_div_iff₀ hr]; nlinarith
    have y0 : 0 < a*r/8 := by positivity
    have e1 : exp (-(a/2*((R-r)^2/r))) ≤ exp (-(a*r/8)) := exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ a/2 by positivity)
      linarith)
    have e2 : (a*r/8)^2/2 ≤ exp (a*r/8) := by
      have := quadratic_le_exp_of_nonneg y0.le
      linarith
    have e3 : r^2*exp (-(a*r/8)) ≤ 128/a^2 := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      calc r^2 = 128/a^2*((a*r/8)^2/2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e2 pos.le
    calc _ ≤ r^2*exp (-(a*r/8)) := mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ 128/a^2 := e3
      _ ≤ (4+128/a^2)*1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left R1 (by positivity)

theorem large_line : ∃ (E : ℝ) (m : ℕ), 0 < E ∧ 1 ≤ m ∧ ∀ n ≥ m, ∀ N ≥ m,
    (p N:ℝ) ≤ E*exp (alpha*((N:ℝ)-n)/√(n:ℝ)) * p n := by
  obtain ⟨B,m₀,B0,m1,G⟩ := second_line
  obtain ⟨c,n₂,c0,n2,K⟩ := count_near
  have a := alpha_pos
  refine ⟨c^2*exp B*(4+128/alpha^2),max m₀ n₂,by positivity,m1.trans (le_max_left _ _),
    fun n hn N hN => ?_⟩
  have hn' := (le_max_left _ _).trans hn
  have hN' := (le_max_left _ _).trans hN
  have np : (0:ℝ) < n := by exact_mod_cast m1.trans hn'
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast m1.trans hN'
  have Np : (0:ℝ) < N := by linarith
  have pn := positive_p n
  have sN := S_pos (m1.trans hN')
  have sn := S_pos (m1.trans hn')
  have k1 := (K N ((le_max_right _ _).trans hN)).2
  have k2 := (K n ((le_max_right _ _).trans hn)).1
  have key := G n hn' N hN'
  have quot := small_quotient a (Real.sqrt_pos.mpr np) (Real.one_le_sqrt.mpr N1)
  rw [Real.sq_sqrt np.le,Real.sq_sqrt Np.le] at quot
  generalize alpha/2*((√(N:ℝ)-√(n:ℝ))^2/√(n:ℝ)) = z at *
  generalize alpha*((N:ℝ)-n)/√(n:ℝ) = X at *
  generalize 4+128/alpha^2 = D at *
  have SS : (S N:ℝ) ≤ S n*(exp X*exp B*exp (-z)) := by
    rw [← exp_add,← exp_add]
    have : (S N:ℝ) = S n*exp (log (S N)-log (S n)) := by
      rw [exp_sub,exp_log sN,exp_log sn]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) sn.le
  refine le_of_mul_le_mul_left ?_ Np
  calc N*(p N:ℝ) ≤ c*S N := k1
    _ ≤ c*((c*(n*p n))*(exp X*exp B*exp (-z))) := by
        refine mul_le_mul_of_nonneg_left (SS.trans ?_) c0.le
        exact mul_le_mul_of_nonneg_right k2 (by positivity)
    _ = c^2*exp B*exp X*p n*(n*exp (-z)) := by ring
    _ ≤ c^2*exp B*exp X*p n*(D*N) := mul_le_mul_of_nonneg_left quot (by positivity)
    _ = _ := by ring

/-- The supporting line. -/
theorem line : ∃ (C : ℝ) (n₁ : ℕ), 0 < C ∧ 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ N : ℕ,
    (p N:ℝ) ≤ C * exp (alpha*((N:ℝ)-n)/√(n:ℝ)) * p n := by
  obtain ⟨E,m,E0,m1,main⟩ := large_line
  have a := alpha_pos
  refine ⟨E*exp (alpha*m),m,by positivity,m1,fun n hn N => ?_⟩
  have pn := positive_p n
  have np : (1:ℝ) ≤ n := by exact_mod_cast m1.trans hn
  have r1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr np
  rcases le_total m N with hN|hN
  · refine (main n hn N hN).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) pn.le
    exact le_mul_of_one_le_right E0.le (one_le_exp (by positivity))
  · have q := main n hn m le_rfl
    have mo : (p N:ℝ) ≤ p m := by exact_mod_cast p_mono hN
    refine mo.trans (q.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ pn.le
    rw [mul_assoc E,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) E0.le
    have : alpha*((m:ℝ)-n)/√(n:ℝ) - alpha*((N:ℝ)-n)/√(n:ℝ) = alpha*((m:ℝ)-N)/√(n:ℝ) := by ring
    have u : alpha*((m:ℝ)-N)/√(n:ℝ) ≤ alpha*m := by
      rw [div_le_iff₀ (by linarith)]
      have x : 0 ≤ alpha*N := by positivity
      have y : alpha*m*1 ≤ alpha*m*√(n:ℝ) := mul_le_mul_of_nonneg_left r1 (by positivity)
      linarith
    linarith

end SignLaws.Line
