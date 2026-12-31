import SignLaws.FixInvert

/-!
# Polynomial statistics are asymptotically normal

Under the uniform distribution on the partitions of `n`, the characteristic function of a
polynomial statistic of the beads converges to that of a normal law.
-/
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Real
namespace SignLaws.Fix
open SignLaws.Long OPAC038 OPAC038.Singletons OPAC038.Tilt OPAC038.Tilt.ExactDegree

/-! ### Logistic means -/

theorem Ew_add (p q : Polynomial ℝ) : Ew (p+q) = Ew p+Ew q := by
  unfold Ew
  rw [← integral_add (pw_int p) (pw_int q)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Polynomial.eval_add]; ring)

theorem Ew_C (c : ℝ) (p : Polynomial ℝ) : Ew (Polynomial.C c*p) = c*Ew p := by
  unfold Ew
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [Polynomial.eval_mul,Polynomial.eval_C]; ring)

theorem Ew_one : Ew 1 = 1 := by
  have := nu_wt 0
  simp only [pow_zero,integral_const,measureReal_univ_eq_one,smul_eq_mul,mul_one,div_one] at this
  unfold Ew
  simp only [Polynomial.eval_one]; exact this.symm

theorem Ew_odd {p : Polynomial ℝ} (h : ∀ x, p.eval (-x) = -p.eval x) : Ew p = 0 := by
  have := integral_neg_eq_self (fun x => p.eval x*wt x) volume
  simp only [h,wt_neg,neg_mul,integral_neg] at this
  unfold Ew; linarith

theorem Ew_sq : Ew (Polynomial.X^2) = 2*Shape.al^2 := by
  have h := mom_wt (j:=2) le_rfl
  have a := Shape.al_pos
  rw [mom_two_one,eq_div_iff (by positivity)] at h
  unfold Ew
  simp only [Polynomial.eval_pow,Polynomial.eval_X]
  rw [← h]; push_cast; ring

/-- The variance after the two conditions. -/
def Va (g : Polynomial ℝ) : ℝ := Ew (g^2) - (Ew g)^2 - (Ew (Polynomial.X*g))^2/Ew (Polynomial.X^2)

theorem complete_square (g : Polynomial ℝ) (t u : ℝ) :
    Ew ((Polynomial.C t+Polynomial.C u*Polynomial.X+g)^2) =
      (t+Ew g)^2+Ew (Polynomial.X^2)*(u+Ew (Polynomial.X*g)/Ew (Polynomial.X^2))^2+Va g := by
  have e : (Polynomial.C t+Polynomial.C u*Polynomial.X+g)^2 =
      Polynomial.C (t^2)*1+(Polynomial.C (u^2)*Polynomial.X^2+(Polynomial.C (2*t*u)*Polynomial.X+
      (g^2+(Polynomial.C (2*t)*g+Polynomial.C (2*u)*(Polynomial.X*g))))) := by
    simp only [Polynomial.C_mul,Polynomial.C_pow]
    have : (Polynomial.C (2:ℝ)) = 2 := rfl
    rw [this]; ring
  have m : Ew (Polynomial.X^2) ≠ 0 := by
    rw [Ew_sq]; have := Shape.al_pos; positivity
  have x : Ew (Polynomial.X) = 0 := Ew_odd fun x => by simp
  rw [e]
  simp only [Ew_add,Ew_C,Ew_one,x]
  unfold Va
  generalize Ew (Polynomial.X^2) = M at *
  field_simp; ring

/-! ### Domination -/

theorem decay {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → (1+r)^4*Real.exp (-(c*r)) ≤ C := by
  refine ⟨(Nat.factorial 4)*(1/c)^4*Real.exp c,by positivity,fun r hr => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c*(1+r)) (by positivity) 4
  rw [div_le_iff₀ (by positivity),mul_pow] at h
  have e : Real.exp (-(c*r)) = Real.exp c*(Real.exp (c*(1+r)))⁻¹ := by
    rw [← Real.exp_neg,← Real.exp_add]; congr 1; ring
  have p := Real.exp_pos (c*(1+r))
  have q := Real.exp_pos c
  rw [e]
  have k : (1+r)^4 ≤ (Nat.factorial 4)*(1/c)^4*Real.exp (c*(1+r)) := by
    have : (1+r)^4 = (1/c)^4*(c^4*(1+r)^4) := by field_simp
    rw [this]
    calc _ ≤ (1/c)^4*(Real.exp (c*(1+r))*(Nat.factorial 4)) := by gcongr
      _ = _ := by ring
  calc (1+r)^4*(Real.exp c*(Real.exp (c*(1+r)))⁻¹) ≤
      ((Nat.factorial 4)*(1/c)^4*Real.exp (c*(1+r)))*(Real.exp c*(Real.exp (c*(1+r)))⁻¹) := by gcongr
    _ = _ := by field_simp; ring

/-- The majorant. -/
theorem majorant {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ L t u : ℝ, 1 ≤ L → |t| ≤ π*√L → |u| ≤ π*(L*√L) →
    Real.exp (-(c*min L (t^2+u^2))) ≤ C*((1+t^2)⁻¹*(1+u^2)⁻¹) := by
  obtain ⟨C,C0,hC⟩ := decay hc
  refine ⟨200*C,by positivity,fun L t u hL ht hu => ?_⟩
  have L0 : 0 < L := by linarith
  have p := Real.pi_pos
  have p2 : π^2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  have sq : √L^2 = L := Real.sq_sqrt L0.le
  have t2 : t^2 ≤ π^2*L := by
    have := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rwa [sq_abs,mul_pow,sq] at this
  have u2 : u^2 ≤ π^2*L^3 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,mul_pow,mul_pow,sq] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  rw [← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have key : (1+t^2)*(1+u^2) ≤ 200*(1+min L (t^2+u^2))^4 := by
    rcases min_cases L (t^2+u^2) with ⟨e,_⟩|⟨e,_⟩ <;> rw [e]
    · have a : 1+t^2 ≤ 10*(1+L) := by nlinarith
      have b : 1+u^2 ≤ 10*(1+L)^3 := by nlinarith [pow_pos L0 3,pow_pos L0 2]
      calc _ ≤ (10*(1+L))*(10*(1+L)^3) := mul_le_mul a b (by positivity) (by positivity)
        _ ≤ _ := by nlinarith [pow_pos (by linarith : 0 < 1+L) 4]
    · have r0 : 0 ≤ t^2+u^2 := by positivity
      have a : (1+t^2)*(1+u^2) ≤ (1+(t^2+u^2))^2 := by nlinarith [sq_nonneg t,sq_nonneg u,mul_nonneg (sq_nonneg t) (sq_nonneg u)]
      have b : (1+(t^2+u^2))^2 ≤ (1+(t^2+u^2))^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [pow_nonneg (by linarith : 0 ≤ 1+(t^2+u^2)) 4]
  have m0 : 0 ≤ min L (t^2+u^2) := le_min L0.le (by positivity)
  have h := hC _ m0
  have ex := Real.exp_pos (-(c*min L (t^2+u^2)))
  calc _ ≤ Real.exp (-(c*min L (t^2+u^2)))*(200*(1+min L (t^2+u^2))^4) := by gcongr
    _ = 200*((1+min L (t^2+u^2))^4*Real.exp (-(c*min L (t^2+u^2)))) := by ring
    _ ≤ _ := by gcongr

/-! ### The limit of the integrals -/

/-- The Gaussian integral. -/
def Ga (g : Polynomial ℝ) : ℂ := ∫ z : ℝ×ℝ,
  Complex.exp ((-(Ew ((Polynomial.C z.1+Polynomial.C z.2*Polynomial.X+g)^2))/2:ℝ))

theorem ig_cont (g : Polynomial ℝ) (n : ℕ) : Continuous (ig g n) := by
  unfold ig pr fc; fun_prop

theorem ig_point (g : Polynomial ℝ) (z : ℝ×ℝ) : Tendsto (fun n => (dom n).indicator (ig g n) z) atTop
    (𝓝 (Complex.exp ((-(Ew ((Polynomial.C z.1+Polynomial.C z.2*Polynomial.X+g)^2))/2:ℝ)))) := by
  have h := pr_limit (Polynomial.C z.1+Polynomial.C z.2*Polynomial.X+g) LS_top LS_ratio
  have p := Real.pi_pos
  have s := sqrt_top.comp LS_top
  obtain ⟨C,hC⟩ := energy
  have ph : Tendsto (fun n => z.2/(LS n*√(LS n))*er n) atTop (𝓝 0) := by
    have t := (tendsto_const_nhds (x:=|z.2| * |C|)).div_atTop s
    refine squeeze_zero_norm' ?_ t
    filter_upwards [hC,LS_top.eventually_ge_atTop 1] with n h1 h2
    have L0 : (0:ℝ) < LS n := by linarith
    have r0 := Real.sqrt_pos.mpr L0
    simp only [Function.comp]
    rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (by positivity : 0 < (LS n:ℝ)*√(LS n))]
    have : |er n| ≤ |C| * LS n := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) L0.le)
    calc _ ≤ |z.2|/(LS n*√(LS n))*(|C| * LS n) := by gcongr
      _ = _ := by field_simp; ring
  have ph' : Tendsto (fun n => Complex.exp ((z.2/(LS n*√(LS n))*er n:ℝ)*Complex.I)) atTop (𝓝 1) := by
    have c : Continuous fun x : ℝ => Complex.exp ((x:ℝ)*Complex.I) := by fun_prop
    have := (c.tendsto 0).comp ph
    rw [Complex.ofReal_zero,zero_mul,Complex.exp_zero] at this
    exact this
  have t := h.mul ph'
  rw [mul_one] at t
  refine t.congr' ?_
  filter_upwards [s.eventually_ge_atTop |z.1|,s.eventually_ge_atTop |z.2|,LS_top.eventually_ge_atTop 1] with n h1 h2 h3
  simp only [Function.comp] at h1 h2
  have L0 : (0:ℝ) < LS n := by linarith
  have r0 := Real.sqrt_pos.mpr L0
  have p1 : 1 ≤ π := by linarith [Real.pi_gt_three]
  have a1 : √(LS n:ℝ) ≤ π*√(LS n:ℝ) := le_mul_of_one_le_left r0.le p1
  have a2 : √(LS n:ℝ) ≤ LS n*√(LS n:ℝ) := le_mul_of_one_le_left r0.le h3
  have a3 : (LS n:ℝ)*√(LS n:ℝ) ≤ π*(LS n*√(LS n:ℝ)) := le_mul_of_one_le_left (by positivity) p1
  have m : z ∈ dom n := ⟨abs_le.mp (h1.trans a1),abs_le.mp (h2.trans (a2.trans a3))⟩
  rw [Set.indicator_of_mem m]
  unfold ig
  congr 1
  congr 1
  funext i
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have := r0.ne'
  field_simp; ring

theorem ig_dom (g : Polynomial ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℝ×ℝ,
    ‖(dom n).indicator (ig g n) z‖ ≤ C*((1+z.1^2)⁻¹*(1+z.2^2)⁻¹) := by
  obtain ⟨M,M0,hM⟩ := majorant (c:=1/3000) (by norm_num)
  obtain ⟨D,D0,hD⟩ := poly_le_exp g
  refine ⟨Real.exp ((D*Real.exp 1)^2)*M,by positivity,?_⟩
  filter_upwards [LS_top.eventually_ge_atTop 1,LS_ratio.eventually_ge_atTop 1] with n h1 h2 z
  have L0 : (0:ℝ) < LS n := by linarith
  have L0' : 0 < LS n := by exact_mod_cast L0
  have r0 := Real.sqrt_pos.mpr L0
  have sq : √(LS n:ℝ)^2 = LS n := Real.sq_sqrt L0.le
  have p := Real.pi_pos
  by_cases m : z ∈ dom n
  · rw [Set.indicator_of_mem m]
    obtain ⟨m1,m2⟩ := m
    have m1 : |z.1| ≤ π*√(LS n) := abs_le.mpr m1
    have m2 : |z.2| ≤ π*(LS n*√(LS n)) := abs_le.mpr m2
    unfold ig
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    have Ln : LS n ≤ n := by
      rw [le_div_iff₀ L0,one_mul] at h2; exact_mod_cast h2
    have b := pr_bound (θ:=z.1/√(LS n)) (v:=z.2/(LS n*√(LS n))) (h:=fun i => g.eval (site n i/LS n)/√(LS n))
      (G:=(D*Real.exp 1)^2) L0' Ln (by rw [abs_div,abs_of_pos r0,div_le_iff₀ r0]; exact m1)
      (by rw [abs_div,abs_of_pos (by positivity : 0 < (LS n:ℝ)*√(LS n)),div_le_iff₀ (by positivity)]; exact m2)
      fun i hi => by
        rw [div_pow,sq]
        refine div_le_div_of_nonneg_right ?_ L0.le
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((hD _).trans ?_) 2
        have : |site n i/LS n| ≤ 1 := by rw [abs_div,abs_of_pos L0,div_le_one L0]; exact hi
        gcongr; linarith
    refine b.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have e1 : (LS n:ℝ)*(z.1/√(LS n))^2 = z.1^2 := by rw [div_pow,sq]; field_simp
    have e2 : (LS n:ℝ)^3*(z.2/(LS n*√(LS n)))^2 = z.2^2 := by rw [div_pow,mul_pow,sq]; field_simp; ring
    rw [e1,e2]
    exact hM (LS n) z.1 z.2 h1 m1 m2
  · rw [Set.indicator_of_not_mem m,norm_zero]; positivity

theorem ig_limit (g : Polynomial ℝ) : Tendsto (fun n => ∫ z in dom n, ig g n z) atTop (𝓝 (Ga g)) := by
  obtain ⟨C,C0,hC⟩ := ig_dom g
  have i : Integrable (fun z : ℝ×ℝ => C*((1+z.1^2)⁻¹*(1+z.2^2)⁻¹)) :=
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul C
  have := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop)
    (F:=fun n z => (dom n).indicator (ig g n) z) _
    (Eventually.of_forall fun n => ((ig_cont g n).aestronglyMeasurable.indicator (dom_meas n)))
    (hC.mono fun n h => Eventually.of_forall h) i (Eventually.of_forall fun z => ig_point g z)
  refine this.congr fun n => ?_
  exact integral_indicator (dom_meas n)

theorem Ga_eq (g : Polynomial ℝ) : Ga g = Complex.exp ((-(Va g)/2:ℝ))*Ga 0 := by
  have v0 : Va 0 = 0 := by
    have : Ew 0 = 0 := by unfold Ew; simp
    unfold Va; simp [this]
  unfold Ga
  simp_rw [complete_square]
  have z0 : Ew 0 = 0 := by unfold Ew; simp
  rw [v0]
  simp only [mul_zero,z0,zero_div,add_zero]
  rw [← integral_const_mul]
  have := integral_add_right_eq_self (μ:=(volume : Measure (ℝ×ℝ)))
    (fun z : ℝ×ℝ => Complex.exp ((-(Va g)/2:ℝ))*Complex.exp ((-(z.1^2+Ew (Polynomial.X^2)*z.2^2)/2:ℝ)))
    (Ew g,Ew (Polynomial.X*g)/Ew (Polynomial.X^2))
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Prod.fst_add,Prod.snd_add]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem Ga_ne : Ga 0 ≠ 0 := by
  have v0 : Va 0 = 0 := by
    have : Ew 0 = 0 := by unfold Ew; simp
    unfold Va; simp [this]
  have a := Shape.al_pos
  have z0 : Ew 0 = 0 := by unfold Ew; simp
  have M : 0 < Ew (Polynomial.X^2) := by rw [Ew_sq]; positivity
  have e : Ga 0 = ((∫ x : ℝ, Real.exp (-(1/2)*x^2))*(∫ x : ℝ, Real.exp (-(Ew (Polynomial.X^2)/2)*x^2)) : ℝ) := by
    unfold Ga
    rw [← integral_prod_mul,← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [complete_square,v0]
    simp only [mul_zero,z0,zero_div,add_zero]
    rw [← Real.exp_add]
    rw [Complex.ofReal_exp]; congr 2; ring
  rw [e,integral_gaussian,integral_gaussian]
  have p := Real.pi_pos
  exact_mod_cast (by positivity : 0 < √(π/(1/2))*√(π/(Ew (Polynomial.X^2)/2))).ne'

/-- **The central limit theorem** for polynomial statistics of a uniform random partition. -/
theorem clt (g : Polynomial ℝ) : Tendsto (fun n : ℕ =>
    (∑ B ∈ beads n n, Complex.exp ((st g n B:ℝ)*Complex.I))/((beads n n).card:ℂ)) atTop
      (𝓝 (Complex.exp ((-(Va g)/2:ℝ)))) := by
  have h := (ig_limit g).div (ig_limit 0) Ga_ne
  rw [Ga_eq g,mul_div_cancel_right₀ _ Ga_ne] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨K,K0,hK⟩ := inversion hn
  have Kc : (K:ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  simp only [Pi.div_apply]
  rw [hK g,hK 0,mul_div_mul_left _ _ Kc]
  congr 1
  have : ∀ B, st 0 n B = 0 := fun B => by unfold st dev; simp
  simp [this]

end SignLaws.Fix
