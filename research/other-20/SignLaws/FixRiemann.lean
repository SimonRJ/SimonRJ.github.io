import SignLaws.LongLaw
import SignLaws.ShapeCumulants
import Mathlib.Data.Complex.ExponentialBounds

/-!
# Sums over the sites

Sums of polynomials of the sites against the occupation numbers are close to integrals
against the logistic law.
-/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Real
namespace SignLaws.Fix
open SignLaws.Long
open scoped Nat

theorem pow_le_exp (n : ℕ) (x : ℝ) : |x|^n ≤ (n.factorial*2^n:ℝ)*Real.exp (|x|/2) := by
  have h := Real.pow_div_factorial_le_exp (|x|/2) (by positivity) n
  rw [div_le_iff₀ (by positivity),div_pow,div_le_iff₀ (by positivity)] at h
  linarith

theorem poly_le_exp (p : Polynomial ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |p.eval x| ≤ C*Real.exp (|x|/2) := by
  refine ⟨∑ i ∈ range (p.natDegree+1), |p.coeff i| * (i.factorial*2^i:ℝ)+1,by positivity,fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range,add_mul,sum_mul]
  have := Real.exp_pos (|x|/2)
  refine le_add_of_le_of_nonneg ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) (by linarith)
  rw [abs_mul,abs_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_exp i x) (abs_nonneg _)

theorem exp_int : Integrable fun x : ℝ => Real.exp (-(|x|/2)) := by
  rw [← integrableOn_univ,← Set.Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  constructor
  · have h : IntegrableOn (fun x : ℝ => Real.exp ((1/2)*x)) (Set.Iic 0) :=
      integrableOn_exp_mul_Iic (by norm_num) 0
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Iic
    have hx : x ≤ 0 := hx
    rw [abs_of_nonpos hx]; congr 1; ring
  · have h : IntegrableOn (fun x : ℝ => Real.exp (-(1/2)*x)) (Set.Ioi 0) :=
      exp_neg_integrableOn_Ioi 0 (by norm_num)
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
    have hx : 0 < x := hx
    rw [abs_of_pos hx]; congr 1; ring

/-- The total mass of the majorant. -/
def Kx : ℝ := ∫ x : ℝ, Real.exp (-(|x|/2))

theorem Kx_nonneg : 0 ≤ Kx := integral_nonneg fun _ => (Real.exp_pos _).le

/-- One cell of a midpoint sum. -/
theorem cell {f f' : ℝ → ℝ} {C L a : ℝ} (hL : 1 ≤ L)
    (hd : ∀ x ∈ Set.Icc (a/L) ((a+1)/L), HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc (a/L) ((a+1)/L), |f' x| ≤ C*Real.exp (-(|x|/2))) :
    |f ((a+1/2)/L)/L - ∫ x in (a/L)..((a+1)/L), f x| ≤
      ∫ x in (a/L)..((a+1)/L), (2*C/L)*Real.exp (-(|x|/2)) := by
  have L0 : 0 < L := by linarith
  have le : a/L ≤ (a+1)/L := by gcongr; linarith
  have cf : ContinuousOn f (Set.uIcc (a/L) ((a+1)/L)) := fun x hx =>
    (hd x (by rwa [Set.uIcc_of_le le] at hx)).continuousAt.continuousWithinAt
  have mid : (a+1/2)/L ∈ Set.Icc (a/L) ((a+1)/L) := ⟨by gcongr; linarith,by gcongr; linarith⟩
  have C0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb _ mid)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have e : f ((a+1/2)/L)/L = ∫ x in (a/L)..((a+1)/L), f ((a+1/2)/L) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp
  rw [e,← intervalIntegral.integral_sub intervalIntegrable_const cf.intervalIntegrable,
    ← Real.norm_eq_abs]
  have pos : 0 ≤ ∫ x in (a/L)..((a+1)/L), (2*C/L)*Real.exp (-(|x|/2)) :=
    intervalIntegral.integral_nonneg le fun _ _ => by positivity
  rw [← abs_of_nonneg pos]
  refine intervalIntegral.norm_integral_le_of_norm_le ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Set.uIoc_of_le le]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_)
  have hy : y ∈ Set.Icc (a/L) ((a+1)/L) := ⟨hy.1.le,hy.2⟩
  have w : (a+1)/L = a/L+1/L := by ring
  have near (z : ℝ) (hz : z ∈ Set.Icc (a/L) ((a+1)/L)) : |z-y| ≤ 1/L := by
    rw [abs_le]; constructor <;> linarith [hz.1,hz.2,hy.1,hy.2]
  have L1 : 1/L ≤ 1 := by rw [div_le_one L0]; exact hL
  have bd : ∀ z ∈ Set.Icc (a/L) ((a+1)/L), ‖f' z‖ ≤ 2*C*Real.exp (-(|y|/2)) := fun z hz => by
    refine (hb z hz).trans ?_
    have : |y| ≤ |z|+1 := by
      have := abs_sub_abs_le_abs_sub y z
      rw [abs_sub_comm] at this
      linarith [near z hz]
    have h2 : Real.exp (1/2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have e : Real.exp (1/2)^2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1/2:ℝ)]
    have : Real.exp (-(|z|/2)) ≤ 2*Real.exp (-(|y|/2)) :=
      calc Real.exp (-(|z|/2)) ≤ Real.exp (1/2 + -(|y|/2)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (1/2)*Real.exp (-(|y|/2)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    calc C*Real.exp (-(|z|/2)) ≤ C*(2*Real.exp (-(|y|/2))) := mul_le_mul_of_nonneg_left this C0
      _ = _ := by ring
  have mv := (convex_Icc (a/L) ((a+1)/L)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) bd hy mid
  refine mv.trans ?_
  have := near _ mid
  rw [Real.norm_eq_abs]
  calc 2*C*Real.exp (-(|y|/2))*|(a+1/2)/L-y| ≤ 2*C*Real.exp (-(|y|/2))*(1/L) := by gcongr
    _ = _ := by ring

/-- Midpoint sums with an error bound. -/
theorem riemann {f f' : ℝ → ℝ} {C L a : ℝ} (hL : 1 ≤ L) (C0 : 0 ≤ C) (m : ℕ)
    (hd : ∀ x ∈ Set.Icc (a/L) ((a+m)/L), HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc (a/L) ((a+m)/L), |f' x| ≤ C*Real.exp (-(|x|/2))) :
    |∑ j ∈ range m, f ((a+j+1/2)/L)/L - ∫ x in (a/L)..((a+m)/L), f x| ≤ 2*C*Kx/L := by
  have L0 : 0 < L := by linarith
  have sub (j : ℕ) (hj : j < m) (x : ℝ) (hx : x ∈ Set.Icc ((a+j)/L) ((a+j+1)/L)) :
      x ∈ Set.Icc (a/L) ((a+m)/L) := by
    have : (j:ℝ)+1 ≤ m := by exact_mod_cast hj
    have h0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    refine ⟨le_trans ?_ hx.1,hx.2.trans ?_⟩
    · exact (div_le_div_iff_of_pos_right L0).mpr (by linarith)
    · exact (div_le_div_iff_of_pos_right L0).mpr (by linarith)
  have adj (g : ℝ → ℝ) (hg : ∀ j < m, IntervalIntegrable g volume ((a+j)/L) ((a+(j+1:ℕ))/L)) :
      ∑ j ∈ range m, ∫ x in ((a+j)/L)..((a+j+1)/L), g x = ∫ x in (a/L)..((a+m)/L), g x := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f:=g) (μ:=volume) (a:=fun j : ℕ => (a+j)/L)
      (n:=m) hg
    simp only [Nat.cast_zero,add_zero] at this
    rw [← this]
    refine sum_congr rfl fun j _ => ?_
    push_cast; rw [add_assoc]
  have intf : ∀ j < m, IntervalIntegrable f volume ((a+j)/L) ((a+(j+1:ℕ))/L) := fun j hj => by
    have le : (a+j)/L ≤ (a+(j+1:ℕ))/L := by gcongr; push_cast; linarith
    refine ContinuousOn.intervalIntegrable fun x hx => ?_
    rw [Set.uIcc_of_le le] at hx
    refine (hd x (sub j hj x ?_)).continuousAt.continuousWithinAt
    push_cast at hx; rwa [← add_assoc] at hx
  rw [← adj f intf,← sum_sub_distrib]
  have cg : Continuous fun x : ℝ => (2*C/L)*Real.exp (-(|x|/2)) := by fun_prop
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => cell hL
    (fun x hx => hd x (sub j (mem_range.mp hj) x hx))
    fun x hx => hb x (sub j (mem_range.mp hj) x hx)).trans ?_)
  rw [adj _ fun j _ => cg.intervalIntegrable _ _,intervalIntegral.integral_const_mul]
  have le : a/L ≤ (a+m)/L := by gcongr; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have : ∫ x in (a/L)..((a+m)/L), Real.exp (-(|x|/2)) ≤ Kx := by
    rw [intervalIntegral.integral_of_le le]
    exact setIntegral_le_integral exp_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  calc 2*C/L*_ ≤ 2*C/L*Kx := by gcongr
    _ = _ := by ring

/-! ### The logistic density -/

/-- The density of the logistic law. -/
def wt (x : ℝ) : ℝ := Real.exp x/(1+Real.exp x)^2

theorem wt_pos (x : ℝ) : 0 < wt x := by unfold wt; positivity

theorem wt_neg (x : ℝ) : wt (-x) = wt x := by
  unfold wt; rw [Real.exp_neg]
  have := Real.exp_pos x
  field_simp; ring

theorem wt_le (x : ℝ) : wt x ≤ Real.exp (-|x|) := by
  have key (y : ℝ) : wt y ≤ Real.exp (-y) := by
    unfold wt
    rw [Real.exp_neg,div_le_iff₀ (by positivity),← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_pos y]
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; exact key x
  · rw [abs_of_nonpos h,← wt_neg]; exact key (-x)

theorem wt_cont : Continuous wt := by
  unfold wt
  exact Real.continuous_exp.div (by fun_prop) fun x => by positivity

/-- The derivative of the density. -/
def wd (x : ℝ) : ℝ := wt x*((1-Real.exp x)/(1+Real.exp x))

theorem wt_deriv (x : ℝ) : HasDerivAt wt (wd x) x := by
  have e := Real.hasDerivAt_exp x
  have := e.div ((e.const_add 1).pow 2) (by positivity)
  refine this.congr_deriv ?_
  unfold wd wt
  have := Real.exp_pos x
  field_simp; ring

theorem wd_le (x : ℝ) : |wd x| ≤ Real.exp (-|x|) := by
  unfold wd
  rw [abs_mul,abs_of_pos (wt_pos x)]
  refine (mul_le_of_le_one_right (wt_pos x).le ?_).trans (wt_le x)
  have := Real.exp_pos x
  rw [abs_div,abs_of_pos (by linarith : 0 < 1+Real.exp x),div_le_one (by linarith),abs_le]
  constructor <;> linarith

theorem exp_half (x : ℝ) : Real.exp (|x|/2)*Real.exp (-|x|) = Real.exp (-(|x|/2)) := by
  rw [← Real.exp_add]; congr 1; ring

theorem pw_le {p : Polynomial ℝ} {C : ℝ} (hC : ∀ x : ℝ, |p.eval x| ≤ C*Real.exp (|x|/2)) (x : ℝ) :
    |p.eval x*wt x| ≤ C*Real.exp (-(|x|/2)) := by
  rw [abs_mul,abs_of_pos (wt_pos x),← exp_half,← mul_assoc]
  exact mul_le_mul (hC x) (wt_le x) (wt_pos x).le ((abs_nonneg _).trans (hC x))

theorem pw_int (p : Polynomial ℝ) : Integrable fun x => p.eval x*wt x := by
  obtain ⟨C,_,hC⟩ := poly_le_exp p
  exact (exp_int.const_mul C).mono' (p.continuous.mul wt_cont).aestronglyMeasurable
    (Eventually.of_forall fun x => pw_le hC x)

/-- The mean with respect to the logistic law. -/
def Ew (p : Polynomial ℝ) : ℝ := ∫ x : ℝ, p.eval x*wt x

theorem site_eq (n : ℕ) (L : ℝ) (i : ℕ) : site n i/L = (-(n:ℝ)+i+1/2)/L := by unfold site; ring

/-- **Sums over the sites** of a polynomial. -/
theorem sites_limit (p : Polynomial ℝ) {L : ℕ → ℕ} (hL : Tendsto (fun n => (L n:ℝ)) atTop atTop)
    (hn : Tendsto (fun n : ℕ => (n:ℝ)/L n) atTop atTop) :
    Tendsto (fun n => (∑ i ∈ range (2*n), p.eval (site n i/L n)*wt (site n i/L n))/L n) atTop (𝓝 (Ew p)) := by
  obtain ⟨C,C0,hC⟩ := poly_le_exp p
  obtain ⟨D,D0,hD⟩ := poly_le_exp (Polynomial.derivative p)
  have i := intervalIntegral_tendsto_integral (pw_int p) (tendsto_neg_atTop_atBot.comp hn) hn
  have e : Tendsto (fun n => 2*(D+C)*Kx/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have d : Tendsto (fun n => (∑ i ∈ range (2*n), p.eval (site n i/L n)*wt (site n i/L n))/L n -
      ∫ x in (-((n:ℝ)/L n))..((n:ℝ)/L n), p.eval x*wt x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ e
    filter_upwards [hL.eventually_ge_atTop 1] with n h1
    have r := riemann (f:=fun x => p.eval x*wt x)
      (f':=fun x => (Polynomial.derivative p).eval x*wt x+p.eval x*wd x) (a:=-(n:ℝ)) h1 (by positivity : 0 ≤ D+C) (2*n)
      (fun x _ => (p.hasDerivAt x).mul (wt_deriv x)) fun x _ => by
        refine (abs_add _ _).trans ?_
        rw [add_mul]
        refine add_le_add (pw_le hD x) ?_
        rw [abs_mul,← exp_half,← mul_assoc]
        exact mul_le_mul (hC x) (wd_le x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))
    rw [Real.norm_eq_abs]
    refine le_of_eq_of_le ?_ r
    congr 2
    · rw [sum_div]; exact sum_congr rfl fun i _ => by rw [site_eq]
    · congr 1
      · ring
      · push_cast; ring
  have := d.add i
  rw [zero_add] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]; ring

/-! ### The occupation numbers -/

theorem occ_wt (n L i : ℕ) : occ n L i*(1-occ n L i) = wt (site n i/L) := by
  unfold occ wt
  have := Real.exp_pos (site n i/L)
  field_simp; ring

/-- `x^l/(1+e^x)`. -/
def fd (l : ℕ) (x : ℝ) : ℝ := x^l*(1/(1+Real.exp x))

theorem fd_deriv (l : ℕ) (x : ℝ) : HasDerivAt (fd (l+1))
    (((l:ℝ)+1)*fd l x - x^(l+1)*wt x) x := by
  have e := ((Real.hasDerivAt_exp x).const_add 1).inv (by positivity)
  have p := hasDerivAt_pow (l+1) x
  have := p.mul e
  unfold fd
  simp only [one_div]
  refine this.congr_deriv ?_
  unfold wt
  rw [Nat.add_sub_cancel]
  push_cast
  have := Real.exp_pos x
  field_simp; ring

theorem fd_le (l : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |fd l x| ≤ C*Real.exp (-(|x|/2)) := by
  refine ⟨l.factorial*2^l,by positivity,fun x hx => ?_⟩
  have e := Real.exp_pos x
  have h : 1/(1+Real.exp x) ≤ Real.exp (-|x|) := by
    rw [abs_of_nonneg hx,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le e (by linarith)
  unfold fd
  rw [abs_mul,abs_pow,abs_of_pos (by positivity : 0 < 1/(1+Real.exp x)),← exp_half,← mul_assoc]
  exact mul_le_mul (pow_le_exp l x) h (by positivity) (by positivity)

theorem fd_cont (l : ℕ) : Continuous (fd l) := by
  unfold fd
  exact (continuous_pow l).mul (continuous_const.div (by fun_prop) fun x => by positivity)

theorem fd_int (l : ℕ) : IntegrableOn (fd l) (Set.Ioi 0) := by
  obtain ⟨C,_,hC⟩ := fd_le l
  exact (exp_int.const_mul C).integrableOn.mono' (fd_cont l).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => hC x (le_of_lt hx)))

theorem fd_tend (l : ℕ) : Tendsto (fd l) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := fd_le l
  have t : Tendsto (fun x : ℝ => C*Real.exp (-(x/2))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul C
    rwa [mul_zero] at this
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_ge_atTop 0] with x hx
  have := hC x hx
  rwa [abs_of_nonneg hx] at this

theorem pow_wt_int (l : ℕ) : Integrable fun x : ℝ => x^l*wt x := by
  have := pw_int (Polynomial.X^l)
  simpa using this

/-- Integration by parts. -/
theorem fd_parts (l : ℕ) : ((l:ℝ)+1)*∫ x in Set.Ioi (0:ℝ), fd l x = ∫ x in Set.Ioi (0:ℝ), x^(l+1)*wt x := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f:=fd (l+1)) (a:=0) (m:=0)
    (f':=fun x => ((l:ℝ)+1)*fd l x - x^(l+1)*wt x) (fd_cont _).continuousAt.continuousWithinAt
    (fun x _ => fd_deriv l x) (((fd_int l).const_mul _).sub (pow_wt_int _).integrableOn) (fd_tend _)
  rw [integral_sub ((fd_int l).const_mul _) (pow_wt_int _).integrableOn,integral_const_mul] at h
  have z : fd (l+1) 0 = 0 := by unfold fd; simp
  rw [z] at h; linarith

theorem wt_half {l : ℕ} (hl : Even l) : ∫ x : ℝ, x^l*wt x = 2*∫ x in Set.Ioi (0:ℝ), x^l*wt x := by
  have h := integral_comp_abs (f:=fun x : ℝ => x^l*wt x)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [hl.pow_abs]
  rcases abs_choice x with a|a <;> rw [a]
  rw [wt_neg]

/-- The logistic variable of the limit shape. -/
theorem nu_wt (j : ℕ) : ∫ x : ℝ, x^j ∂Shape.nu = (∫ x : ℝ, x^j*wt x)/(2*π)^j := by
  rw [Shape.nu_integral (continuous_pow j).aestronglyMeasurable]
  set ph : ℝ → ℝ := fun x => Real.exp x/(1+Real.exp x)
  have im : ph '' Set.univ = Set.Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨x,_,rfl⟩
      have := Real.exp_pos x
      exact ⟨by positivity,by change Real.exp x/(1+Real.exp x) < 1; rw [div_lt_one (by positivity)]; linarith⟩
    · rintro ⟨h0,h1⟩
      refine ⟨Real.log (u/(1-u)),trivial,?_⟩
      have : 0 < 1-u := by linarith
      simp only [ph]
      rw [Real.exp_log (by positivity)]
      field_simp
  have hd : ∀ x ∈ Set.univ, HasDerivWithinAt ph (wt x) Set.univ x := fun x _ => by
    have e := Real.hasDerivAt_exp x
    have := e.div (e.const_add 1) (by positivity)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    unfold wt
    congr 1; ring
  have inj : Set.InjOn ph Set.univ := by
    intro x _ y _ h
    have hx := Real.exp_pos x
    have hy := Real.exp_pos y
    simp only [ph] at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact Real.exp_injective (by linarith)
  have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd inj fun u => Shape.lx u^j
  rw [im] at this
  rw [this,Measure.restrict_univ,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  have hx := Real.exp_pos x
  have : Shape.lx (ph x) = x/(2*π) := by
    unfold Shape.lx
    congr 1
    have : ph x/(1-ph x) = Real.exp x := by simp only [ph]; field_simp
    rw [this,Real.log_exp]
  rw [this,abs_of_pos (wt_pos x),smul_eq_mul,div_pow]; ring

theorem mom_wt {j : ℕ} (hj : 2 ≤ j) : Shape.mom j = (∫ x : ℝ, x^j*wt x)/(j*Shape.al^j) := by
  rw [Shape.mom_eq hj,nu_wt,div_pow]
  have := Real.pi_pos
  have := Shape.al_pos
  have : (j:ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- The moments of odd degree as occupation integrals. -/
theorem fd_mom {l : ℕ} (hl : Odd l) : 2*∫ x in Set.Ioi (0:ℝ), fd l x = Shape.al^(l+1)*Shape.mom (l+1) := by
  have l1 : 1 ≤ l := hl.pos
  rw [mom_wt (by omega),wt_half hl.add_one,← fd_parts]
  have := Shape.al_pos
  have : (l:ℝ)+1 ≠ 0 := by positivity
  push_cast
  field_simp; ring

/-- The area of the limit shape. -/
theorem mom_two_one : Shape.mom 2 = 1 := by
  rw [Shape.mom_two]
  have a0 := Shape.al_pos
  set a := Shape.al
  have ex (k : ℕ) : ∫ t in Set.Ioi (0:ℝ), Real.exp (-(((k:ℝ)+1)*a)*t) = 1/(((k:ℝ)+1)*a) := by
    rw [integral_exp_mul_Ioi (by have : 0 < ((k:ℝ)+1)*a := by positivity
                                 linarith)]
    rw [mul_zero,Real.exp_zero,neg_div_neg_eq]
  have ei (k : ℕ) : IntegrableOn (fun t => Real.exp (-(((k:ℝ)+1)*a)*t)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by positivity)
  have z := (hasSum_nat_add_iff' (f:=fun n : ℕ => 1/(n:ℝ)^2) 1).mpr hasSum_zeta_two
  simp only [range_one,sum_singleton,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    div_zero,sub_zero] at z
  have key := hasSum_integral_of_summable_integral_norm (μ:=volume.restrict (Set.Ioi (0:ℝ)))
    (F:=fun (k : ℕ) (t : ℝ) => 1/(((k:ℝ)+1)*a)*Real.exp (-(((k:ℝ)+1)*a)*t)) (fun k => (ei k).const_mul _) (by
      have : (fun k : ℕ => ∫ t in Set.Ioi (0:ℝ), ‖1/(((k:ℝ)+1)*a)*Real.exp (-(((k:ℝ)+1)*a)*t)‖) =
          fun k : ℕ => 1/a^2*(1/((k+1:ℕ):ℝ)^2) := by
        funext k
        have : ∀ t : ℝ, ‖1/(((k:ℝ)+1)*a)*Real.exp (-(((k:ℝ)+1)*a)*t)‖ =
            1/(((k:ℝ)+1)*a)*Real.exp (-(((k:ℝ)+1)*a)*t) := fun t => by
          rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
        simp_rw [this]
        rw [integral_const_mul,ex]
        push_cast; field_simp; ring
      rw [this]
      exact z.summable.mul_left _)
  have lhs : (fun k : ℕ => ∫ t in Set.Ioi (0:ℝ), 1/(((k:ℝ)+1)*a)*Real.exp (-(((k:ℝ)+1)*a)*t)) =
      fun k : ℕ => 1/a^2*(1/((k+1:ℕ):ℝ)^2) := by
    funext k
    rw [integral_const_mul,ex]; push_cast; field_simp; ring
  rw [lhs] at key
  have v := key.unique (z.mul_left (1/a^2))
  have s : ∫ t in Set.Ioi (0:ℝ), Shape.edgeFn t =
      ∫ t in Set.Ioi (0:ℝ), ∑' k : ℕ, 1/(((k:ℝ)+1)*a)*Real.exp (-(((k:ℝ)+1)*a)*t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    have q : |Real.exp (-(a*t))| < 1 := by
      rw [abs_of_pos (Real.exp_pos _),← Real.exp_zero,Real.exp_lt_exp]
      have : 0 < a*t := by positivity
      linarith
    have := (Real.hasSum_pow_div_log_of_abs_lt_one q).mul_left (1/a)
    beta_reduce
    unfold Shape.edgeFn
    rw [show -Real.log (1-Real.exp (-(Shape.al*t)))/Shape.al = 1/a*(-Real.log (1-Real.exp (-(a*t)))) by ring,
      ← this.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [← Real.exp_nat_mul]
    have : ((k+1:ℕ):ℝ)*(-(a*t)) = -(((k:ℝ)+1)*a)*t := by push_cast; ring
    rw [this]; field_simp; ring
  rw [s,v]
  have : a^2 = π^2/6 := by
    show Shape.al^2 = _
    unfold Shape.al
    rw [div_pow,Real.sq_sqrt (by norm_num)]
  rw [this]
  have := Real.pi_pos
  field_simp

/-! ### Means -/

theorem occ_reflect {n L j : ℕ} (hj : j < n) : occ n L (n-1-j) = 1 - occ n L (n+j) ∧
    site n (n-1-j) = -((j:ℝ)+1/2) ∧ site n (n+j) = (j:ℝ)+1/2 := by
  have a : site n (n-1-j) = -((j:ℝ)+1/2) := by
    unfold site
    rw [show n-1-j = n-(j+1) by omega,Nat.cast_sub (by omega)]; push_cast; ring
  have b : site n (n+j) = (j:ℝ)+1/2 := by unfold site; push_cast; ring
  refine ⟨?_,a,b⟩
  unfold occ
  rw [a,b,neg_div,Real.exp_neg]
  have := Real.exp_pos (((j:ℝ)+1/2)/L)
  field_simp; ring

theorem split_sum (n : ℕ) (f : ℕ → ℝ) : ∑ i ∈ range (2*n), f i =
    ∑ j ∈ range n, f (n-1-j) + ∑ j ∈ range n, f (n+j) := by
  rw [two_mul,sum_range_add,← sum_range_reflect]

/-- The mean of a power sum of the sites, measured from the vacuum. -/
def me (n L l : ℕ) : ℝ := ∑ i ∈ range (2*n), occ n L i*site n i^l - ∑ i ∈ range n, site n i^l

theorem me_even {n L l : ℕ} (hl : Even l) : me n L l = 0 := by
  unfold me
  rw [split_sum,← sum_range_reflect (fun i => site n i^l),← sum_add_distrib,← sum_sub_distrib]
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨a,b,c⟩ := occ_reflect (L:=L) (mem_range.mp hj)
  rw [a,b,c,hl.neg_pow]; ring

theorem me_odd {n L l : ℕ} (hL : 0 < L) (hl : Odd l) : me n L l =
    2*(L:ℝ)^(l+1)*∑ j ∈ range n, fd l ((0+j+1/2)/L)/L := by
  unfold me
  rw [split_sum,← sum_range_reflect (fun i => site n i^l),← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨a,b,c⟩ := occ_reflect (L:=L) (mem_range.mp hj)
  have L0 : (L:ℝ) ≠ 0 := by positivity
  rw [a,b,c,hl.neg_pow]
  unfold fd occ
  rw [c,zero_add,div_pow]
  field_simp; ring

theorem fd_sum (l : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (L : ℝ), 1 ≤ L →
    |∑ j ∈ range n, fd (l+1) ((0+j+1/2)/L)/L - ∫ x in (0:ℝ)..(n/L), fd (l+1) x| ≤ C/L := by
  obtain ⟨C,C0,hC⟩ := fd_le l
  set D : ℝ := ((l+1).factorial*2^(l+1))
  have D0 : 0 < D := by positivity
  refine ⟨2*(((l:ℝ)+1)*C+D)*Kx+1,by have := Kx_nonneg; positivity,fun n L hL => ?_⟩
  have r := riemann (f:=fd (l+1)) (f':=fun x => ((l:ℝ)+1)*fd l x - x^(l+1)*wt x) (a:=0) hL
    (by positivity : 0 ≤ ((l:ℝ)+1)*C+D) n (fun x _ => fd_deriv l x) fun x hx => by
      have x0 : 0 ≤ x := by have := hx.1; rwa [zero_div] at this
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (l:ℝ)+1),add_mul (((l:ℝ)+1)*C) D,mul_assoc]
      refine add_le_add (mul_le_mul_of_nonneg_left (hC x x0) (by positivity)) ?_
      rw [abs_mul,abs_pow,abs_of_pos (wt_pos x),← exp_half,← mul_assoc]
      exact mul_le_mul (pow_le_exp _ x) (wt_le x) (wt_pos x).le (by positivity)
  rw [zero_div,zero_add] at r
  refine r.trans ?_
  gcongr; linarith

/-- **The means of odd degree.** -/
theorem me_limit {l : ℕ} (hl : Odd l) {L : ℕ → ℕ} (hL : Tendsto (fun n => (L n:ℝ)) atTop atTop)
    (hn : Tendsto (fun n : ℕ => (n:ℝ)/L n) atTop atTop) :
    Tendsto (fun n => me n (L n) l/(L n:ℝ)^(l+1)) atTop (𝓝 (Shape.al^(l+1)*Shape.mom (l+1))) := by
  obtain ⟨k,rfl⟩ : ∃ k, l = k+1 := ⟨l-1,by have := hl.pos; omega⟩
  obtain ⟨C,C0,hC⟩ := fd_sum k
  have a := intervalIntegral_tendsto_integral_Ioi 0 (fd_int (k+1)) hn
  have b : Tendsto (fun n => ∑ j ∈ range n, fd (k+1) ((0+j+1/2)/L n)/L n -
      ∫ x in (0:ℝ)..(n/L n), fd (k+1) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hL : Tendsto (fun n => C/(L n:ℝ)) atTop (𝓝 0))
    filter_upwards [hL.eventually_ge_atTop 1] with n h1 using hC n _ h1
  have c := (b.add a).const_mul 2
  rw [zero_add,fd_mom hl] at c
  refine c.congr' ?_
  filter_upwards [hL.eventually_ge_atTop 1] with n h1
  have L0 : 0 < L n := by exact_mod_cast (by linarith : (0:ℝ) < L n)
  rw [me_odd L0 hl]
  have : (L n:ℝ)^(k+1+1) ≠ 0 := by positivity
  field_simp; ring

end SignLaws.Fix
