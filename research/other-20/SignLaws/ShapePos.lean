import SignLaws.ShapeCurve
import SignLaws.ShapeAsym

/-!
# The sign of the residue coefficient

The function `exp (K Psi)` with odd `K = 2j + 1` has an expansion in powers of `w`. The coefficient of
`1/w` has the sign `(-1)^j`. The function `rise` along the curve starts at zero, increases, and
tends to a positive multiple of this coefficient.
-/
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped Real
namespace SignLaws.Shape

/-- Real coefficients, and none of odd degree. -/
def ER (p : ℂ[X]) : Prop := ∀ n, (p.coeff n).im = 0 ∧ (Odd n → p.coeff n = 0)

theorem ER_add {p q : ℂ[X]} (hp : ER p) (hq : ER q) : ER (p+q) := fun n => by
  rw [Polynomial.coeff_add]
  refine ⟨by rw [Complex.add_im,(hp n).1,(hq n).1,add_zero],fun h => ?_⟩
  rw [(hp n).2 h,(hq n).2 h,add_zero]

theorem ER_mul {p q : ℂ[X]} (hp : ER p) (hq : ER q) : ER (p*q) := fun n => by
  rw [Polynomial.coeff_mul]
  constructor
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Complex.mul_im,(hp _).1,(hq _).1]; ring
  · intro h
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [← Finset.mem_antidiagonal.mp hx] at h
    rcases Nat.even_or_odd x.1 with e|o
    · rw [(hq _).2 (by rcases Nat.even_or_odd x.2 with e2|o2
                       · exact absurd h (Nat.not_odd_iff_even.mpr (e.add e2))
                       · exact o2),mul_zero]
    · rw [(hp _).2 o,zero_mul]

theorem ER_C (r : ℝ) : ER (Polynomial.C (r:ℂ)) := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h; exact ⟨Complex.ofReal_im _,fun h => absurd h (by decide)⟩
  · exact ⟨rfl,fun _ => rfl⟩

theorem ER_pow {p : ℂ[X]} (hp : ER p) (m : ℕ) : ER (p^m) := by
  induction m with
  | zero => rw [pow_zero]; simpa using ER_C 1
  | succ m ih => rw [pow_succ]; exact ER_mul ih hp

theorem ER_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (h : ∀ i ∈ s, ER (f i)) :
    ER (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp
  | insert _ _ hn ih =>
    rw [Finset.sum_insert hn]
    exact ER_add (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem moment_form (j : ℕ) : ∫ x : ℝ, ((0:ℂ)+Complex.I*x)^j ∂nu =
    Complex.I^j*((∫ x : ℝ, x^j ∂nu : ℝ):ℂ) := by
  have e : ((∫ x : ℝ, x^j ∂nu : ℝ):ℂ) = ∫ x : ℝ, ((x^j:ℝ):ℂ) ∂nu := integral_ofReal.symm
  rw [e,← integral_const_mul]
  congr 1; funext x; rw [zero_add,mul_pow]; push_cast; rfl

theorem moment_odd {j : ℕ} (hj : Odd j) : ∫ x : ℝ, x^j ∂nu = 0 := by
  have := nu_symm (f:=fun x : ℝ => x^j) (by fun_prop)
  simp only [hj.neg_pow,integral_neg] at this
  linarith

theorem mp_ER (J : ℕ) : ER (mp J 0) := by
  unfold mp
  refine ER_sum _ _ fun j _ => ?_
  rw [moment_form]
  intro n
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    rcases Nat.even_or_odd n with e|o
    · refine ⟨?_,fun o => absurd o (Nat.not_odd_iff_even.mpr e)⟩
      obtain ⟨l,rfl⟩ := e
      have : Complex.I^(l+l) = ((-1:ℝ)^l : ℝ) := by
        rw [← two_mul,pow_mul,Complex.I_sq]; push_cast; rfl
      rw [this,show ((-1:ℂ)^(l+l+1)*((((-1:ℝ)^l:ℝ):ℂ)*((∫ x : ℝ, x^(l+l) ∂nu : ℝ):ℂ))/((l+l:ℕ):ℂ)) =
        (((-1)^(l+l+1)*((-1)^l*(∫ x : ℝ, x^(l+l) ∂nu))/((l+l:ℕ):ℝ) : ℝ):ℂ) by push_cast; ring]
      exact Complex.ofReal_im _
    · rw [moment_odd o]; simp
  · exact ⟨rfl,fun _ => rfl⟩

/-- The truncated exponential series. -/
def ser (K J : ℕ) : ℂ[X] := ∑ m ∈ Finset.range (J+1),
  Polynomial.C (((1/(m.factorial:ℝ):ℝ)):ℂ)*(Polynomial.C ((K:ℝ):ℂ)*mp J 0)^m

theorem ser_ER (K J : ℕ) : ER (ser K J) :=
  ER_sum _ _ fun _ _ => ER_mul (ER_C _) (ER_pow (ER_mul (ER_C _) (mp_ER J)) _)

theorem poly_bounded (p : ℂ[X]) : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    p.continuous.continuousOn
  refine ⟨|B|+1,by positivity,fun z hz => ?_⟩
  have := hB z (by simpa using hz)
  linarith [le_abs_self B]

theorem mp_zero (J : ℕ) : (mp J 0).coeff 0 = 0 := by
  unfold mp
  rw [Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; simp
  · rfl

theorem truncate (p : ℂ[X]) (N : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
    ‖p.eval z - ∑ i ∈ Finset.range N, p.coeff i*z^i‖ ≤ B*‖z‖^N := by
  set M := p.natDegree+1
  refine ⟨∑ i ∈ Finset.Ico N (N+M), ‖p.coeff i‖+1,
    by have : 0 ≤ ∑ i ∈ Finset.Ico N (N+M), ‖p.coeff i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
       linarith,fun z hz => ?_⟩
  rw [Polynomial.eval_eq_sum_range' (n:=N+M) (by omega),Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le N) (Nat.le_add_right N M),add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [add_mul,one_mul,Finset.sum_mul]
  have : ∑ i ∈ Finset.Ico N (N+M), ‖p.coeff i*z^i‖ ≤ ∑ i ∈ Finset.Ico N (N+M), ‖p.coeff i‖*‖z‖^N := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz (Finset.mem_Ico.mp hi).1)
      (norm_nonneg _)
  linarith [pow_nonneg (norm_nonneg z) N]

theorem ser_eval (K J : ℕ) (z : ℂ) : (ser K J).eval z =
    ∑ m ∈ Finset.range (J+1), (K*(mp J 0).eval z)^m/m.factorial := by
  unfold ser
  rw [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_C]
  push_cast; ring

/-- The power of the reciprocal transform as a polynomial in `w` and a multiple of `1/w`. -/
theorem F_expand (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 2 ≤ ‖w‖ → -(1/2) ≤ w.re →
    ‖F K w - w^K*∑ i ∈ Finset.range (K+2), (ser K (K+1)).coeff i*(1/w)^i‖ ≤ C/‖w‖^2 := by
  obtain ⟨C,C0,hC⟩ := Psi_expand (K+1)
  set q := mp (K+1) 0
  obtain ⟨B1,b1,hB1⟩ := poly_bounded q.divX
  obtain ⟨B2,b2,hB2⟩ := truncate (ser K (K+1)) (K+2)
  set A := (K*B1)
  have A0 : 0 ≤ A := by positivity
  refine ⟨Real.exp A*(K*C*Real.exp (K*C))+A^(K+2)*Real.exp A+B2,by positivity,fun w hw hr => ?_⟩
  have w0 : (0:ℝ) < ‖w‖ := by linarith
  have wn : w ≠ 0 := norm_pos_iff.mp w0
  set z := 1/w
  have zn : ‖z‖ = 1/‖w‖ := by unfold z; rw [norm_div,norm_one]
  have z1 : ‖z‖ ≤ 1 := by rw [zn,div_le_one w0]; linarith
  have z0 := norm_nonneg z
  set e := Psi w - Complex.log w - q.eval z
  have he : ‖e‖ ≤ C*‖z‖^(K+2) := by
    refine (hC w hw hr).trans_eq ?_
    rw [zn]; field_simp
  set x := (K:ℂ)*q.eval z
  have hx : ‖x‖ ≤ A*‖z‖ := by
    have : q.eval z = q.divX.eval z*z := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add q,mp_zero]
      simp
    unfold x
    rw [this,norm_mul,norm_mul,Complex.norm_natCast,mul_assoc,← mul_assoc,mul_assoc]
    calc _ ≤ (K:ℝ)*(B1*‖z‖) := by gcongr; exact hB1 z z1
      _ = _ := by ring
  have hx1 : ‖x‖ ≤ A := hx.trans (mul_le_of_le_one_right A0 z1)
  have fe : F K w = w^K*(Complex.exp x*Complex.exp (K*e)) := by
    unfold F
    have : (K:ℂ)*Psi w = K*Complex.log w + (x+K*e) := by unfold x e; ring
    rw [this,Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_log wn]
  have ke : ‖(K:ℂ)*e‖ ≤ K*C*‖z‖^(K+2) := by
    rw [norm_mul,Complex.norm_natCast,mul_assoc]; gcongr
  have ke1 : ‖(K:ℂ)*e‖ ≤ K*C := ke.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ z0 z1))
  have t1 : ‖Complex.exp (K*e) - 1‖ ≤ K*C*‖z‖^(K+2)*Real.exp (K*C) := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp (K*e) 1
    simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one] at this
    exact this.trans (by gcongr)
  have t2 : ‖Complex.exp x - (ser K (K+1)).eval z‖ ≤ (A*‖z‖)^(K+2)*Real.exp A := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp x (K+2)
    rw [ser_eval]
    exact this.trans (by gcongr)
  have t3 := hB2 z z1
  have t4 : ‖Complex.exp x‖ ≤ Real.exp A := (Complex.norm_exp_le_exp_norm x).trans (Real.exp_le_exp.mpr hx1)
  have all : ‖Complex.exp x*Complex.exp (K*e) - ∑ i ∈ Finset.range (K+2), (ser K (K+1)).coeff i*z^i‖ ≤
      (Real.exp A*(K*C*Real.exp (K*C))+A^(K+2)*Real.exp A+B2)*‖z‖^(K+2) := by
    have : Complex.exp x*Complex.exp (K*e) - ∑ i ∈ Finset.range (K+2), (ser K (K+1)).coeff i*z^i =
        Complex.exp x*(Complex.exp (K*e)-1) + (Complex.exp x - (ser K (K+1)).eval z) +
        ((ser K (K+1)).eval z - ∑ i ∈ Finset.range (K+2), (ser K (K+1)).coeff i*z^i) := by ring
    rw [this]
    have s1 : ‖Complex.exp x*(Complex.exp (K*e)-1)‖ ≤ Real.exp A*(K*C*‖z‖^(K+2)*Real.exp (K*C)) := by
      rw [norm_mul]; gcongr
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add s1 t2)) t3).trans_eq ?_)
    rw [mul_pow]; ring
  rw [fe,← mul_sub,norm_mul,norm_pow]
  calc _ ≤ ‖w‖^K*((Real.exp A*(K*C*Real.exp (K*C))+A^(K+2)*Real.exp A+B2)*‖z‖^(K+2)) := by gcongr
    _ = _ := by rw [zn,pow_add]; field_simp; ring

theorem pow_diff {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (n : ℕ) :
    ‖a^n-b^n‖ ≤ n*R^(n-1)*‖a-b‖ := by
  have R0 : 0 ≤ R := (norm_nonneg a).trans ha
  rw [← geom_sum₂_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (R^(n-1)) fun i hi => ?_).trans_eq ?_)
  · have hi := Finset.mem_range.mp hi
    rw [norm_mul,norm_pow,norm_pow]
    calc _ ≤ R^i*R^(n-1-i) := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; omega
  · rw [Finset.card_range,nsmul_eq_mul]

/-- The curve approaches the imaginary axis faster than any power. -/
theorem curve_close (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 2 ≤ y → |(cv y).re| ≤ C/y^N := by
  obtain ⟨C,C0,hC⟩ := Psi_expand (N+1)
  refine ⟨13*C,by positivity,fun y hy => ?_⟩
  have y0 : 0 < y := by linarith
  obtain ⟨h1,h2,h3,h4⟩ := cv_spec y0
  -- the imaginary part on the axis
  have ax : |(Psi (y*Complex.I)).im - π/2| ≤ C/y^(N+2) := by
    have n : ‖(y:ℂ)*Complex.I‖ = y := by simp [abs_of_pos y0]
    have h := hC (y*Complex.I) (by rw [n]; exact hy) (by simp)
    rw [n] at h
    have i := (Complex.abs_im_le_norm _).trans h
    have e1 : (Complex.log (y*Complex.I)).im = π/2 := by
      rw [Complex.log_im,Complex.arg_real_mul _ y0,Complex.arg_I]
    have e2 : ((mp (N+1) 0).eval (1/((y:ℂ)*Complex.I))).im = 0 := by
      rw [Polynomial.eval_eq_sum_range,Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases Nat.even_or_odd j with ⟨l,rfl⟩|o
      · have : (1/((y:ℂ)*Complex.I))^(l+l) = (((-1)^l*(1/y)^(l+l) : ℝ):ℂ) := by
          rw [one_div,mul_inv,mul_pow,Complex.inv_I,← two_mul l,pow_mul (-Complex.I),neg_sq,Complex.I_sq]
          push_cast; rw [one_div]; ring
        rw [this,Complex.mul_im,Complex.ofReal_im,(mp_ER _ _).1]; ring
      · rw [(mp_ER _ _).2 o,zero_mul,Complex.zero_im]
    rw [Complex.sub_im,Complex.sub_im,e1,e2,sub_zero] at i
    exact i
  -- the slope
  have sl : ∀ x ∈ Icc (cv y).re 0, (D (x+y*Complex.I)).im ≤ -(2/(25*y^2)) := by
    intro x hx
    have x1 : -(1/2) ≤ x := by linarith [hx.1]
    refine (D_im_le (w:=x+y*Complex.I) (by simpa using x1) (by simpa using y0) ⌈y⌉₊).trans ?_
    have c1 := Nat.le_ceil y
    have c2 := Nat.ceil_lt_add_one y0.le
    have r : ((x:ℂ)+y*Complex.I).re = x := by simp
    have i : ((x:ℂ)+y*Complex.I).im = y := by simp
    rw [r,i]
    set m := x+1/2+(⌈y⌉₊:ℝ)
    have m1 : y ≤ m := by unfold m; linarith
    have m2 : m ≤ 2*y := by unfold m; linarith [hx.2]
    apply neg_le_neg
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k1 : m^2+y^2 ≤ 5*y^2 := by nlinarith
    calc 2*(m^2+y^2)^2 ≤ 2*(5*y^2)^2 := by gcongr
      _ = 2*y*y*(25*y^2) := by ring
      _ ≤ _ := by gcongr
  have mv := (convex_Icc (cv y).re 0).image_sub_le_mul_sub_of_deriv_le
    (f:=fun x : ℝ => (Psi (x+y*Complex.I)).im)
    (fun x hx => (im_path y0 (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      exact (im_path y0 (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
    (C:=-(2/(25*y^2))) (fun x hx => by
      rw [interior_Icc] at hx
      rw [(im_path y0 (by linarith [hx.1])).deriv]
      exact sl x ⟨hx.1.le,hx.2.le⟩) _ (left_mem_Icc.mpr h3.le) _ (right_mem_Icc.mpr h3.le) h3.le
  have e : (((cv y).re:ℂ)+y*Complex.I) = cv y := by
    conv_rhs => rw [← point_form (cv y),h1]
  beta_reduce at mv
  rw [e,h4,Complex.ofReal_zero,zero_add,zero_sub] at mv
  have ax := (abs_le.mp ax).1
  rw [abs_of_neg h3,le_div_iff₀ (by positivity)]
  have k : 2/(25*y^2)*(-(cv y).re) ≤ C/y^(N+2) := by linarith
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)] at k
  have k2 : (2*(-(cv y).re*y^N))*y^2 ≤ (25*C)*y^2 := by
    calc _ = 2*(-(cv y).re)*y^(N+2) := by ring
      _ ≤ _ := k
      _ = _ := by ring
  have := le_of_mul_le_mul_right k2 (by positivity)
  linarith

end SignLaws.Shape
