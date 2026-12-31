import Hopkins.ContourPattern
import Hopkins.Phases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The two signs at nearby angles

If `L (α - θ)` and `L (β - θ)` converge to `a` and `c`, and the angle `L θ` converges to
`X` on the circle, then the product of the two polynomials has the sign opposite to that
of `sin (X + a) * sin (X + c)`, as soon as this number is not zero.
-/
noncomputable section
open Filter Topology Hopkins
namespace SignLaws

theorem chebU_cos (α : ℝ) (n : ℕ) :
    chebU (Real.cos α) n * Real.sin α = Real.sin ((n+1) * α) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU]
  | one => simp only [chebU]; norm_num [Real.sin_two_mul]; ring
  | more n ih ih' =>
    simp only [chebU]
    push_cast at ih' ⊢
    have e1 : ((n:ℝ)+2+1)*α = ((n:ℝ)+1+1)*α + α := by ring
    have e2 : ((n:ℝ)+1)*α = ((n:ℝ)+1+1)*α - α := by ring
    rw [e2,Real.sin_sub] at ih
    rw [e1,Real.sin_add]
    linear_combination 2 * Real.cos α * ih' - ih

theorem chebT_cos (α : ℝ) (n : ℕ) : chebT (Real.cos α) n = Real.cos (n * α) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more n ih ih' =>
    simp only [chebT]
    push_cast at ih' ⊢
    have e1 : ((n:ℝ)+2)*α = ((n:ℝ)+1)*α + α := by ring
    have e2 : (n:ℝ)*α = ((n:ℝ)+1)*α - α := by ring
    rw [e2,Real.cos_sub] at ih
    rw [e1,Real.cos_add]
    linear_combination 2 * Real.cos α * ih' - ih

variable {L : ℕ → ℕ} {α β : ℕ → ℝ} {θ X a c : ℝ}

/-- The angle `L θ` converges to `X` on the circle. -/
def PhaseTo (L : ℕ → ℕ) (θ X : ℝ) : Prop :=
  Tendsto (fun i => Real.sin (L i * θ)) atTop (𝓝 (Real.sin X)) ∧
  Tendsto (fun i => Real.cos (L i * θ)) atTop (𝓝 (Real.cos X))

theorem PhaseTo.sin (h : PhaseTo L θ X)
    (ha : Tendsto (fun i => (L i:ℝ) * (α i - θ)) atTop (𝓝 a)) :
    Tendsto (fun i => Real.sin (L i * α i)) atTop (𝓝 (Real.sin (X+a))) := by
  have s := (Real.continuous_sin.tendsto a).comp ha
  have c := (Real.continuous_cos.tendsto a).comp ha
  rw [Real.sin_add]
  refine ((h.1.mul c).add (h.2.mul s)).congr fun i => ?_
  simp only [Function.comp_apply]
  rw [← Real.sin_add]; congr 1; ring

theorem angle_limit (hL : Tendsto L atTop atTop)
    (ha : Tendsto (fun i => (L i:ℝ) * (α i - θ)) atTop (𝓝 a)) :
    Tendsto α atTop (𝓝 θ) := by
  have hL' : Tendsto (fun i => (L i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have := (ha.div_atTop hL').add_const θ
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hL.eventually_ge_atTop 1] with i hi
  have : (L i:ℝ) ≠ 0 := by positivity
  field_simp

/-- After a positive scaling the product converges. -/
theorem product_limit (h0 : 0 < Real.sin θ) (hL : Tendsto L atTop atTop) (h : PhaseTo L θ X)
    (ha : Tendsto (fun i => (L i:ℝ) * (α i - θ)) atTop (𝓝 a))
    (hc : Tendsto (fun i => (L i:ℝ) * (β i - θ)) atTop (𝓝 c)) :
    ∃ p : ℕ → ℝ, (∀ᶠ i in atTop, 0 < p i) ∧ Tendsto (fun i => p i *
      (chebU (Real.cos (α i)) (L i - 1) * chebCube (Real.cos (β i)) (L i - 3))) atTop
      (𝓝 (-(Real.sin (X+a) * Real.sin (X+c)))) := by
  have hL' : Tendsto (fun i => (L i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have inv : Tendsto (fun i => ((L i:ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hL'
  have sa := (Real.continuous_sin.tendsto θ).comp (angle_limit hL ha)
  have sb := (Real.continuous_sin.tendsto θ).comp (angle_limit hL hc)
  have cb := (Real.continuous_cos.tendsto θ).comp (angle_limit hL hc)
  have ea := h.sin ha
  have eb := h.sin hc
  simp only [Function.comp_def] at sa sb cb
  refine ⟨fun i => Real.sin (α i) * (Real.sin (β i))^4 * 8 * ((L i:ℝ)⁻¹)^2 / Real.sin (β i),?_,?_⟩
  · filter_upwards [sa.eventually_const_lt h0,sb.eventually_const_lt h0,
      hL.eventually_ge_atTop 1] with i h1 h2 h3
    have : (0:ℝ) < L i := by positivity
    positivity
  -- the remainder tends to zero
  have rem : Tendsto (fun i => ((L i:ℝ)⁻¹)^2 * (1 + 2 * Real.cos (β i)^2) *
        Real.sin (L i * β i) / (Real.sin (β i))^2 -
      3 * (L i:ℝ)⁻¹ * Real.cos (β i) * Real.cos (L i * β i) / Real.sin (β i))
      atTop (𝓝 0) := by
    have r1 := (((inv.pow 2).mul (((cb.pow 2).const_mul 2).const_add 1)).mul eb).div (sb.pow 2)
      (pow_ne_zero 2 h0.ne')
    have bd : Tendsto (fun i => (L i:ℝ)⁻¹ * Real.cos (L i * β i)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) inv
      rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.abs_cos_le_one _)
    have r2 := ((bd.mul cb).const_mul 3).div sb h0.ne'
    have := r1.sub r2
    simp only [zero_pow two_ne_zero,zero_mul,zero_div,mul_zero,sub_zero] at this
    refine this.congr fun i => ?_
    simp only [Pi.div_apply]; ring
  have main := (ea.mul ((eb.neg).add rem))
  rw [add_zero,mul_neg] at main
  refine main.congr' ?_
  filter_upwards [sa.eventually_const_lt h0,sb.eventually_const_lt h0,
    hL.eventually_ge_atTop 3] with i h1 h2 h3
  have l0 : (0:ℝ) < L i := by positivity
  have u1 := chebU_cos (α i) (L i - 1)
  have u2 := chebU_cos (β i) (L i - 1)
  have t2 := chebT_cos (β i) (L i)
  have cl := chebCube_closed (Real.cos (β i)) (L i) h3
  have e : ((L i - 1 : ℕ):ℝ) + 1 = L i := by
    have : L i - 1 + 1 = L i := by omega
    exact_mod_cast this
  rw [e] at u1 u2
  have sq : 1 - Real.cos (β i)^2 = Real.sin (β i)^2 := by rw [← Real.sin_sq_add_cos_sq (β i)]; ring
  rw [sq,t2] at cl
  rw [← u1,← u2]
  have cu : Real.sin (β i)^4 * 8 * chebCube (Real.cos (β i)) (L i - 3) =
      -((L i:ℝ)^2 * Real.sin (β i)^2 - 1 - 2*Real.cos (β i)^2) *
        chebU (Real.cos (β i)) (L i - 1) -
        3 * L i * Real.cos (β i) * Real.cos (L i * β i) := by linear_combination cl
  have : Real.sin (α i) * Real.sin (β i)^4 * 8 * ((L i:ℝ)⁻¹)^2 / Real.sin (β i) *
      (chebU (Real.cos (α i)) (L i - 1) * chebCube (Real.cos (β i)) (L i - 3)) =
      chebU (Real.cos (α i)) (L i - 1) * Real.sin (α i) * (((L i:ℝ)⁻¹)^2 / Real.sin (β i) *
        (Real.sin (β i)^4 * 8 * chebCube (Real.cos (β i)) (L i - 3))) := by ring
  rw [this,cu]
  congr 1
  field_simp
  ring

theorem product_negative (h0 : 0 < Real.sin θ) (hL : Tendsto L atTop atTop) (h : PhaseTo L θ X)
    (ha : Tendsto (fun i => (L i:ℝ) * (α i - θ)) atTop (𝓝 a))
    (hc : Tendsto (fun i => (L i:ℝ) * (β i - θ)) atTop (𝓝 c))
    (hs : 0 < Real.sin (X+a) * Real.sin (X+c)) :
    ∀ᶠ i in atTop, chebU (Real.cos (α i)) (L i - 1) * chebCube (Real.cos (β i)) (L i - 3) < 0 := by
  obtain ⟨p,hp,hl⟩ := product_limit h0 hL h ha hc
  filter_upwards [hp,hl.eventually_lt_const (neg_neg_of_pos hs)] with i h1 h2
  exact neg_of_mul_neg_right h2 h1.le

theorem product_positive (h0 : 0 < Real.sin θ) (hL : Tendsto L atTop atTop) (h : PhaseTo L θ X)
    (ha : Tendsto (fun i => (L i:ℝ) * (α i - θ)) atTop (𝓝 a))
    (hc : Tendsto (fun i => (L i:ℝ) * (β i - θ)) atTop (𝓝 c))
    (hs : Real.sin (X+a) * Real.sin (X+c) < 0) :
    ∀ᶠ i in atTop, 0 < chebU (Real.cos (α i)) (L i - 1) * chebCube (Real.cos (β i)) (L i - 3) := by
  obtain ⟨p,hp,hl⟩ := product_limit h0 hL h ha hc
  filter_upwards [hp,hl.eventually_const_lt (neg_pos.mpr hs)] with i h1 h2
  exact pos_of_mul_pos_right h2 h1.le

/-- Every sequence has a subsequence along which the phase converges. -/
theorem exists_phase (L : ℕ → ℕ) (θ : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X : ℝ, PhaseTo (L ∘ φ) θ X := by
  have hc : IsCompact (Metric.sphere (0:ℂ) 1) := isCompact_sphere _ _
  obtain ⟨w,hw,φ,hφ,hl⟩ := hc.tendsto_subseq (x := fun i => Complex.exp (((L i * θ : ℝ):ℂ) * Complex.I))
    (fun i => mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I _))
  refine ⟨φ,hφ,w.arg,?_⟩
  have nw : ‖w‖ = 1 := by simpa using hw
  have e : w = Complex.exp (((w.arg : ℝ):ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w,nw]
    simp
  have i := (Complex.continuous_im.tendsto w).comp hl
  have r := (Complex.continuous_re.tendsto w).comp hl
  rw [e] at i r
  simp only [Function.comp_def,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re,
    Complex.arg_exp_mul_I] at i r
  exact ⟨i,r⟩

end SignLaws
