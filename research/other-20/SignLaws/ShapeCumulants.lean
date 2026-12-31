import SignLaws.ShapeArea
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The free cumulants of the limit shape

The free cumulants are computed from the content moments by the usual inversion formula. Those of odd
index vanish and those of even index are positive. The generating function is given by the
logarithmic derivative of the Gamma function.
-/
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped Real
namespace SignLaws.Shape

/-- The polynomial with the content moments as coefficients. -/
def momPoly (k : ℕ) : ℝ[X] := ∑ j ∈ Finset.Icc 2 k, Polynomial.C (mom j)*X^j

/-- The free cumulants of the limit shape. With `G` the Cauchy transform of the transition measure,
`log (z G(z)) = ∑ mom j / z^j`, and the `k`-th free cumulant is `-1/(k-1)` times the coefficient of
`1/z` in `G(z)^(-(k-1))`. -/
def cum (k : ℕ) : ℝ := -(1/((k:ℝ)-1))*
  ∑ m ∈ Finset.range (k+1), (-((k:ℝ)-1))^m/m.factorial*((momPoly k)^m).coeff k

/-- The scaling factor. -/
def lam : ℂ := -Complex.I*((al/(2*π):ℝ):ℂ)

theorem lam_ne : lam ≠ 0 := by
  have := al_pos
  have := Real.pi_pos
  unfold lam
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (by positivity))

theorem mp_scale (k : ℕ) : mp k 0 =
    -(((momPoly k).map Complex.ofRealHom).comp (Polynomial.C lam*X)) := by
  have a0 := al_pos
  have p0 := Real.pi_pos
  ext n
  rw [Polynomial.coeff_neg,Polynomial.comp_C_mul_X_coeff,Polynomial.coeff_map]
  unfold mp momPoly
  rw [Polynomial.finset_sum_coeff,Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq,Finset.sum_ite_eq]
  by_cases h : n ∈ Finset.Icc 2 k
  · have hh := Finset.mem_Icc.mp h
    rw [if_pos h,if_pos (Finset.mem_range.mpr (by omega)),mom_eq hh.1,moment_form]
    generalize (∫ x : ℝ, x^n ∂nu) = I
    have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have one : ((2*π/al)^n*(al/(2*π))^n : ℝ) = 1 := by
      rw [← mul_pow,show 2*π/al*(al/(2*π)) = 1 by field_simp,one_pow]
    have one' : (((2*π/al)^n:ℝ):ℂ)*(((al/(2*π))^n:ℝ):ℂ) = 1 := by
      rw [← Complex.ofReal_mul,one,Complex.ofReal_one]
    have l : lam^n = (-1)^n*Complex.I^n*(((al/(2*π))^n:ℝ):ℂ) := by
      unfold lam; rw [neg_mul,neg_pow,mul_pow]; push_cast; ring
    rw [l]
    simp only [Complex.ofRealHom_eq_coe]
    rw [Complex.ofReal_div,Complex.ofReal_mul]
    calc _ = -((-1)^n*Complex.I^n*I/n) := by rw [pow_succ]; ring
      _ = -((-1)^n*Complex.I^n*I/n*((((2*π/al)^n:ℝ):ℂ)*(((al/(2*π))^n:ℝ):ℂ))) := by rw [one',mul_one]
      _ = _ := by push_cast; ring
  · rw [if_neg h]
    simp only [map_zero,zero_mul,neg_zero]
    split_ifs with g
    · have g := Finset.mem_range.mp g
      have : n = 0 ∨ n = 1 := by
        by_contra q
        exact h (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      rcases this with rfl|rfl
      · simp
      · rw [moment_form,moment_odd odd_one]; simp
    · rfl

/-- The cumulant as the coefficient in the expansion. -/
theorem ser_cum {K : ℕ} (hK : 0 < K) :
    (ser K (K+1)).coeff (K+1) = ((-(K*cum (K+1)):ℝ):ℂ)*lam^(K+1) := by
  have K0 : (K:ℝ) ≠ 0 := by positivity
  have c : -(K*cum (K+1)) = ∑ m ∈ Finset.range (K+2),
      (-(K:ℝ))^m/m.factorial*((momPoly (K+1))^m).coeff (K+1) := by
    unfold cum
    rw [show ((K+1:ℕ):ℝ)-1 = K by push_cast; ring]
    field_simp
  rw [c]
  unfold ser
  rw [Polynomial.finset_sum_coeff,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul,mul_pow,← Polynomial.C_pow,Polynomial.coeff_C_mul,mp_scale,neg_pow,
    ← Polynomial.pow_comp,← Polynomial.map_pow,
    show ((-1:ℂ[X])^m) = Polynomial.C ((-1:ℂ)^m) by simp,Polynomial.coeff_C_mul,
    Polynomial.comp_C_mul_X_coeff,Polynomial.coeff_map]
  simp only [Complex.ofRealHom_eq_coe]
  push_cast
  rw [neg_pow (K:ℂ)]
  ring

/-- **Theorem 1.3(iii), odd index.** -/
theorem cum_odd {k : ℕ} (hk : Odd k) (h3 : 3 ≤ k) : cum k = 0 := by
  obtain ⟨K,rfl⟩ : ∃ K, k = K+1 := ⟨k-1,by omega⟩
  have h := ser_cum (K:=K) (by omega)
  rw [(ser_ER K (K+1) (K+1)).2 hk] at h
  have h := (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ lam_ne)
  have h : -(K*cum (K+1)) = 0 := by exact_mod_cast h
  have K0 : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left K0

/-- **Theorem 1.3(iii), even index.** -/
theorem cum_even {k : ℕ} (hk : Even k) (h2 : 2 ≤ k) : 0 < cum k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = 2*j+1+1 := by obtain ⟨a,rfl⟩ := hk; exact ⟨a-1,by omega⟩
  have h := ser_cum (K:=2*j+1) (by omega)
  have s := coeff_sign j
  have a0 := al_pos
  have p0 := Real.pi_pos
  have l : lam^(2*j+1+1) = (((-1)^(j+1)*(al/(2*π))^(2*j+1+1) : ℝ):ℂ) := by
    unfold lam
    rw [mul_pow,show (2*j+1+1) = 2*(j+1) by ring,pow_mul (-Complex.I),neg_sq,Complex.I_sq]
    push_cast; ring
  rw [l,← Complex.ofReal_mul] at h
  rw [show 2*j+2 = 2*j+1+1 by rfl,h,Complex.ofReal_re] at s
  have sq : ((-1:ℝ)^j)*(-1)^j = 1 := by rw [← mul_pow]; simp
  have e : (-1:ℝ)^j*(-(((2*j+1:ℕ):ℝ)*cum (2*j+1+1))*((-1)^(j+1)*(al/(2*π))^(2*j+1+1))) =
      (((-1:ℝ)^j)*(-1)^j)*(((2*j+1:ℕ):ℝ)*(al/(2*π))^(2*j+1+1))*cum (2*j+1+1) := by
    rw [pow_succ (-1:ℝ) j]; ring
  rw [e,sq,one_mul] at s
  exact (mul_pos_iff_of_pos_left (by positivity)).mp s

/-! ### The generating function -/

/-- The digamma function on the positive reals. -/
def dig (x : ℝ) : ℝ := deriv (fun t => Real.log (Real.Gamma t)) x

theorem lg_diff {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ (fun t => Real.log (Real.Gamma t)) x := by
  refine (Real.differentiableAt_Gamma fun m h => ?_).log (Real.Gamma_pos_of_pos hx).ne'
  have := Nat.cast_nonneg (α:=ℝ) m
  linarith

theorem lg_step {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x+1)) = Real.log x + Real.log (Real.Gamma x) := by
  rw [Real.Gamma_add_one hx.ne',Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

theorem dig_step {x : ℝ} (hx : 0 < x) : dig (x+1) = 1/x + dig x := by
  have a : HasDerivAt (fun t => Real.log (Real.Gamma (t+1))) (dig (x+1)) x := by
    have := (lg_diff (x:=x+1) (by linarith)).hasDerivAt.comp x ((hasDerivAt_id x).add_const 1)
    rwa [mul_one] at this
  have b : HasDerivAt (fun t => Real.log t+Real.log (Real.Gamma t)) (x⁻¹+dig x) x :=
    (Real.hasDerivAt_log hx.ne').add (lg_diff hx).hasDerivAt
  have e : (fun t => Real.log (Real.Gamma (t+1))) =ᶠ[𝓝 x]
      fun t => Real.log t+Real.log (Real.Gamma t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht using lg_step ht
  rw [one_div]; exact a.unique (b.congr_of_eventuallyEq e)

theorem dig_mono : MonotoneOn dig (Ioi 0) :=
  Real.convexOn_log_Gamma.monotoneOn_deriv fun _ hx => lg_diff hx

theorem dig_mid {x : ℝ} (hx : 0 < x) : dig x ≤ Real.log x ∧ Real.log x ≤ dig (x+1) := by
  obtain ⟨c,hc,e⟩ := exists_deriv_eq_slope (fun t => Real.log (Real.Gamma t)) (show x < x+1 by linarith)
    (fun t ht => (lg_diff (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (lg_diff (hx.trans ht.1)).differentiableWithinAt)
  have : dig c = Real.log x := by
    unfold dig; rw [e,lg_step hx]; ring
  rw [← this]
  exact ⟨dig_mono hx (hx.trans hc.1) hc.1.le,
    dig_mono (hx.trans hc.1) (show 0 < x+1 by linarith) hc.2.le⟩

/-- The function `Psi` on the positive reals. -/
theorem Psi_dig {w : ℝ} (hw : 0 < w) : (Psi w).re = dig (w+1/2) := by
  obtain ⟨C,C0,hC⟩ := Psi_expand 0
  have per (n : ℕ) : dig (w+1/2) - (Psi w).re = dig (w+n+1/2) - (Psi (w+n:ℝ)).re := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih]
      have a := dig_step (x:=w+n+1/2) (by positivity)
      have b := congrArg Complex.re (Psi_step (w:=(w+n:ℝ)) (by rw [Complex.ofReal_re]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
      rw [show ((w+n:ℝ):ℂ)+1/2 = ((w+n+1/2:ℝ):ℂ) by push_cast; ring,
        show ((w+n:ℝ):ℂ)+1 = ((w+(n+1:ℕ):ℝ):ℂ) by push_cast; ring,
        show (1:ℂ)/((w+n+1/2:ℝ):ℂ) = ((1/(w+n+1/2):ℝ):ℂ) by push_cast; ring,
        Complex.sub_re,Complex.ofReal_re] at b
      rw [b,show w+(n+1:ℕ)+1/2 = w+n+1/2+1 by push_cast; ring,a]; ring
  have bd (n : ℕ) (hn : 2 ≤ n) : |dig (w+1/2) - (Psi w).re| ≤ (C+2)/n := by
    have n0 : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [per n]
    set r := w+n
    have r0 : (n:ℝ) ≤ r := by unfold r; linarith
    have rp : 0 < r := by linarith
    have h := hC r (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]; linarith)
      (by rw [Complex.ofReal_re]; linarith)
    have z : (mp 0 0).eval (1/(r:ℂ)) = 0 := by unfold mp; simp
    rw [z,sub_zero,← Complex.ofReal_log rp.le,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,
      zero_add,pow_one] at h
    have h := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re,Complex.ofReal_re] at h
    have d1 := (dig_mid (x:=r+1/2) (by linarith)).1
    have d2 := (dig_mid (x:=r-1/2) (by linarith)).2
    rw [show r-1/2+1 = r+1/2 by ring] at d2
    have l1 : Real.log (r+1/2) ≤ Real.log r + 1/r := by
      have := Real.log_le_sub_one_of_pos (show 0 < (r+1/2)/r by positivity)
      rw [Real.log_div (by linarith) rp.ne',add_div,div_self rp.ne'] at this
      have : 1/2/r ≤ 1/r := by gcongr; norm_num
      linarith
    have l2 : Real.log r - 1/r ≤ Real.log (r-1/2) := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < (r-1/2)/r by apply div_pos <;> linarith)
      rw [Real.log_div (by linarith) rp.ne',inv_div] at this
      have k : r/(r-1/2) ≤ 1+1/r := by
        rw [div_le_iff₀ (by linarith)]
        have : (1+1/r)*(r-1/2) = r+1/2-1/(2*r) := by field_simp; ring
        rw [this]
        have : 1/(2*r) ≤ 1/2 := by apply one_div_le_one_div_of_le <;> linarith
        linarith
      linarith
    have h := abs_le.mp h
    have tot : |dig (r+1/2) - (Psi r).re| ≤ (C+2)/r := by
      have e1 : (C+2)/r = C/r+1/r+1/r := by ring
      have : 0 < 1/r := by positivity
      rw [e1,abs_le]; constructor <;> linarith [h.1,h.2]
    exact tot.trans (by gcongr)
  have lim : Tendsto (fun n : ℕ => (C+2)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have := ge_of_tendsto lim (by filter_upwards [eventually_ge_atTop 2] with n hn using bd n hn)
  have := abs_nonpos_iff.mp this
  linarith

/-- **Theorem 1.3(iii), the generating function.** Write `z = 2πi w/α` with a positive real `w`. The
content moments are the coefficients in the asymptotic expansion of
`log z - log (2πi/α) - ψ(1/2 + w) = log w - ψ(1/2 + w)`, where `ψ` is the logarithmic derivative of
the Gamma function. Hence `1/G(z) = (2πi/α) exp ψ(1/2 + αz/(2πi))` as an asymptotic expansion. -/
theorem generating (J : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 2 ≤ w →
    ‖((Real.log w - dig (w+1/2) : ℝ):ℂ) -
      ∑ j ∈ Finset.Icc 2 J, (mom j:ℂ)/(2*π*Complex.I*w/al)^j‖ ≤ C/w^(J+1) := by
  obtain ⟨C,C0,hC⟩ := Psi_expand J
  refine ⟨C,C0,fun w hw => ?_⟩
  have w0 : 0 < w := by linarith
  have a0 := al_pos
  have p0 := Real.pi_pos
  have h := hC w (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos w0]; exact hw)
    (by rw [Complex.ofReal_re]; linarith)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos w0] at h
  refine le_trans (le_of_eq ?_) h
  rw [← norm_neg]
  congr 1
  have P : Psi w = ((dig (w+1/2):ℝ):ℂ) := by
    rw [← Psi_dig w0]
    apply Complex.ext
    · simp
    · rw [Psi_real (by linarith),Complex.ofReal_im]
  have E : (mp J 0).eval (1/(w:ℂ)) =
      -∑ j ∈ Finset.Icc 2 J, (mom j:ℂ)/(2*π*Complex.I*w/al)^j := by
    rw [mp_scale,Polynomial.eval_neg,Polynomial.eval_comp,Polynomial.eval_map]
    unfold momPoly
    rw [Polynomial.eval₂_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Complex.ofRealHom_eq_coe]
    rw [div_eq_mul_inv (mom j:ℂ),← inv_pow]
    congr 2
    unfold lam
    have h1 : (al:ℂ) ≠ 0 := by exact_mod_cast a0.ne'
    have h2 : (π:ℂ) ≠ 0 := by exact_mod_cast p0.ne'
    have h3 : (w:ℂ) ≠ 0 := by exact_mod_cast w0.ne'
    have h4 := Complex.I_ne_zero
    rw [inv_div,eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2) h4) h3)]
    push_cast
    field_simp
    linear_combination (-(2:ℂ)*al*π*w)*Complex.I_sq
  rw [P,E,← Complex.ofReal_log w0.le]
  push_cast; ring

/-- The first moment is the area, which is one. -/
theorem mom_two : mom 2 = ∫ t in Ioi (0:ℝ), edgeFn t := by
  unfold mom; norm_num

end SignLaws.Shape

/-- **Theorem 1.3(iii)**: the free cumulants of the limit shape vanish for odd index and are
positive for even index. -/
theorem SignLaws.shape_cumulants (k : ℕ) (hk : 2 ≤ k) :
    (Odd k → Shape.cum k = 0) ∧ (Even k → 0 < Shape.cum k) :=
  ⟨fun h => Shape.cum_odd h (by obtain ⟨a,rfl⟩ := h; omega),fun h => Shape.cum_even h hk⟩
