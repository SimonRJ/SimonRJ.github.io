import SignLaws.Blaschke
import SignLaws.Cosum

/-!
# Sums with a forced sign pattern are small

A sum `∑ c_j v_j^k w_j^m` whose signs alternate too regularly in `k` or in `m`
has many real zeros in one of the two variables, and must then be small.
-/
noncomputable section
open Finset
open scoped Classical
namespace SignLaws.Alternate

/-- Many zeros in separated intervals. -/
theorem separated {M a : ℝ} (ha : 0 < a) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hM : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M) (T : Finset ℕ) (lo hi : ℕ → ℝ)
    (h1 : ∀ c, a ≤ lo c) (h2 : ∀ c d, c < d → hi c < lo d)
    (h0 : ∀ c ∈ T, ∃ x : ℝ, lo c ≤ x ∧ x ≤ hi c ∧ f x = 0) :
    ‖f a‖ ≤ M*Real.exp (-∑ c ∈ T, 2*a/(hi c+a)) := by
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  choose! x x1 x2 x3 using h0
  have inj : Set.InjOn x T := by
    intro c hc d hd e
    rcases lt_trichotomy c d with h|h|h
    · have := h2 c d h; have := x2 c hc; have := x1 d hd; linarith
    · exact h
    · have := h2 d c h; have := x2 d hd; have := x1 c hc; linarith
  have h := Blaschke.zeros ha (T.image x) (fun y hy => by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact (h1 c).trans (x1 c hc)) hf hM fun y hy => by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact x3 c hc
  rw [sum_image inj] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) M0)
  refine sum_le_sum fun c hc => ?_
  have := x1 c hc
  have := x2 c hc
  have := h1 c
  exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- A finite sum of powers as an entire function. -/
theorem power_sum (J : Finset ℕ) (c v : ℕ → ℝ) (hv : ∀ j ∈ J, 0 < v j ∧ v j ≤ 1) {M : ℝ}
    (hc : ∑ j ∈ J, |c j| ≤ M) : ∃ (f : ℂ → ℂ) (g : ℝ → ℝ), Differentiable ℂ f ∧ Continuous g ∧
      (∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M) ∧ (∀ x : ℝ, f x = (g x:ℂ)) ∧
      ∀ k : ℕ, g k = ∑ j ∈ J, c j*v j^k := by
  refine ⟨fun z => ∑ j ∈ J, (c j:ℂ)*Complex.exp (z*(Real.log (v j):ℂ)),
    fun x => ∑ j ∈ J, c j*Real.exp (x*Real.log (v j)),?_,?_,fun z hz => ?_,fun x => ?_,fun k => ?_⟩
  · refine Differentiable.sum fun j _ => ?_
    fun_prop
  · fun_prop
  · refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun j hj => ?_) hc)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.re_mul_ofReal]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonneg_of_nonpos hz (Real.log_nonpos (hv j hj).1.le (hv j hj).2)
  · push_cast; rfl
  · refine sum_congr rfl fun j hj => ?_
    rw [Real.exp_nat_mul,Real.exp_log (hv j hj).1]

theorem crossing {g : ℝ → ℝ} (hg : Continuous g) {x y : ℝ} (hxy : x ≤ y) (h : g x*g y ≤ 0) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ g z = 0 := by
  have : (0:ℝ) ∈ Set.uIcc (g x) (g y) := by
    rw [Set.mem_uIcc]
    by_contra q
    push_neg at q
    rcases mul_nonpos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · have := q.2 b; linarith
    · have := q.1 a; linarith
  obtain ⟨z,hz,e⟩ := intermediate_value_uIcc hg.continuousOn this
  rw [Set.uIcc_of_le hxy] at hz
  exact ⟨z,hz.1,hz.2,e⟩

theorem opposite {e s : ℝ} (he : e = 1 ∨ e = -1) (hs : s = 1 ∨ s = -1) {a : ℕ} {X Y : ℝ}
    (h1 : 0 ≤ e*(-1)^a*s*X) (h2 : 0 ≤ e*(-1)^(a+1)*s*Y) : X*Y ≤ 0 := by
  have h := mul_nonneg h1 h2
  have ee : e*e = 1 := by rcases he with h|h <;> rw [h] <;> norm_num
  have ss : s*s = 1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have aa : (-1:ℝ)^a*(-1)^a = 1 := by rw [← mul_pow]; norm_num
  have : e*(-1)^a*s*X*(e*(-1)^(a+1)*s*Y) = -(X*Y) := by
    rw [pow_succ]
    calc _ = -(e*e)*(s*s)*((-1:ℝ)^a*(-1)^a)*(X*Y) := by ring
      _ = _ := by rw [ee,ss,aa]; ring
  linarith

/-- **The bound from a regular sign pattern.** -/
theorem small {J : Finset ℕ} {c v w : ℕ → ℝ}
    (hv : ∀ j ∈ J, (0 < v j ∧ v j ≤ 1) ∧ 0 < w j ∧ w j ≤ 1) {M : ℝ} (hc : ∑ j ∈ J, |c j| ≤ M)
    {m : ℕ} (hm : 1 ≤ m) {F : ℕ → ℕ → ℝ}
    (hF : ∀ a b, F a b = ∑ j ∈ J, c j*v j^(2*m+a)*w j^(m+b)) {e : ℝ} (he : e = 1 ∨ e = -1)
    {s : ℕ → ℝ} (hs : ∀ j, s j = 1 ∨ s j = -1) (T : Finset ℕ)
    (hA : ∀ d ∈ T, ∀ i < 3, 0 ≤ e*(-1)^(4*d+i)*s (4*d+i)*F (4*d+i) 0)
    (hB : ∀ d ∈ T, ∀ i < 2, 0 ≤ e*(-1)^(2*d+i)*s (2*(2*d+i))*F 0 (2*d+i)) :
    F 0 0^2 ≤ M^2*Real.exp (-∑ d ∈ T, 2*(m:ℝ)/(2*m+2*d+1)) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have M0 : 0 ≤ M := (sum_nonneg fun j _ => abs_nonneg _).trans hc
  have shrink (u : ℕ → ℝ) (hu : ∀ j ∈ J, 0 < u j ∧ u j ≤ 1) (k : ℕ) :
      ∑ j ∈ J, |c j*u j^k| ≤ M := by
    refine (sum_le_sum fun j hj => ?_).trans hc
    rw [abs_mul,abs_of_nonneg (pow_nonneg (hu j hj).1.le k)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hu j hj).1.le (hu j hj).2)
  obtain ⟨f,g,f1,g1,f2,fg,gA⟩ := power_sum J (fun j => c j*w j^m) v (fun j hj => (hv j hj).1)
    (shrink w (fun j hj => (hv j hj).2) m)
  obtain ⟨f',g',f1',g1',f2',fg',gB⟩ := power_sum J (fun j => c j*v j^(2*m)) w
    (fun j hj => (hv j hj).2) (shrink v (fun j hj => (hv j hj).1) (2*m))
  have A (a : ℕ) : g ((2*m+a:ℕ):ℝ) = F a 0 := by
    rw [gA,hF]; exact sum_congr rfl fun j _ => by rw [Nat.add_zero]; ring
  have B (b : ℕ) : g' ((m+b:ℕ):ℝ) = F 0 b := by
    rw [gB,hF]; exact sum_congr rfl fun j _ => by rw [Nat.add_zero]
  -- every index gives a zero of one of the two functions
  have zero (d : ℕ) (hd : d ∈ T) :
      (∃ x : ℝ, (m:ℝ)+2*d ≤ x ∧ x ≤ m+2*d+1 ∧ f' x = 0) ∨
      ∃ x : ℝ, 2*(m:ℝ)+4*d ≤ x ∧ x ≤ 2*m+4*d+2 ∧ f x = 0 := by
    have b0 := hB d hd 0 (by norm_num)
    have b1 := hB d hd 1 (by norm_num)
    have a0 := hA d hd 0 (by norm_num)
    have a1 := hA d hd 1 (by norm_num)
    have a2 := hA d hd 2 (by norm_num)
    simp only [Nat.add_zero] at b0 a0
    rw [show 2*(2*d) = 4*d by ring] at b0
    rw [show 2*(2*d+1) = 4*d+2 by ring] at b1
    by_cases h : s (4*d) = s (4*d+2)
    · left
      rw [← h] at b1
      have o := opposite he (hs _) b0 b1
      rw [← B,← B] at o
      obtain ⟨z,z1,z2,z3⟩ := crossing g1' (by push_cast; linarith) o
      push_cast at z1 z2
      exact ⟨z,by linarith,by linarith,by rw [fg',z3]; simp⟩
    · right
      have : s (4*d) = s (4*d+1) ∨ s (4*d+1) = s (4*d+2) := by
        rcases hs (4*d) with x|x <;> rcases hs (4*d+1) with y|y <;> rcases hs (4*d+2) with z|z <;>
          simp [x,y,z] at h ⊢
      rcases this with q|q
      · rw [← q] at a1
        have o := opposite he (hs _) a0 a1
        rw [← A,← A] at o
        obtain ⟨z,z1,z2,z3⟩ := crossing g1 (by push_cast; linarith) o
        push_cast at z1 z2
        exact ⟨z,by linarith,by linarith,by rw [fg,z3]; simp⟩
      · rw [← q] at a2
        have o := opposite he (hs _) a1 a2
        rw [← A,← A] at o
        obtain ⟨z,z1,z2,z3⟩ := crossing g1 (by push_cast; linarith) o
        push_cast at z1 z2
        exact ⟨z,by linarith,by linarith,by rw [fg,z3]; simp⟩
  let P (d : ℕ) : Prop := ∃ x : ℝ, (m:ℝ)+2*d ≤ x ∧ x ≤ m+2*d+1 ∧ f' x = 0
  have cast (c d : ℕ) (h : c < d) : (c:ℝ)+1 ≤ d := by exact_mod_cast h
  have r1 := separated m0 f1' f2' (T.filter P) (fun d => m+2*d) (fun d => m+2*d+1)
    (fun d => by
      have : (0:ℝ) ≤ d := Nat.cast_nonneg d
      dsimp only; linarith) (fun c d h => by have := cast c d h; dsimp only; linarith)
    fun d hd => (mem_filter.mp hd).2
  have r2 := separated (a:=2*(m:ℝ)) (by linarith) f1 f2 (T.filter fun d => ¬ P d)
    (fun d => 2*m+4*d) (fun d => 2*m+4*d+2)
    (fun d => by
      have : (0:ℝ) ≤ d := Nat.cast_nonneg d
      dsimp only; linarith) (fun c d h => by have := cast c d h; dsimp only; linarith)
    fun d hd => (zero d (mem_filter.mp hd).1).resolve_left (mem_filter.mp hd).2
  have e1 : ‖f' (m:ℝ)‖ = |F 0 0| := by
    have := B 0
    rw [Nat.add_zero] at this
    rw [fg',this,Complex.norm_real,Real.norm_eq_abs]
  have e2 : ‖f ((2*(m:ℝ) : ℝ))‖ = |F 0 0| := by
    have := A 0
    rw [Nat.add_zero] at this; push_cast at this
    rw [fg,this,Complex.norm_real,Real.norm_eq_abs]
  rw [e1] at r1
  rw [e2] at r2
  have w1 : ∑ d ∈ T.filter P, 2*(m:ℝ)/(m+2*d+1+m) = ∑ d ∈ T.filter P, 2*(m:ℝ)/(2*m+2*d+1) :=
    sum_congr rfl fun d _ => by congr 1; ring
  have w2 : ∑ d ∈ T.filter (fun d => ¬ P d), 2*(2*(m:ℝ))/(2*m+4*d+2+2*m) =
      ∑ d ∈ T.filter (fun d => ¬ P d), 2*(m:ℝ)/(2*m+2*d+1) :=
    sum_congr rfl fun d _ => by
      rw [show 2*(m:ℝ)+4*d+2+2*m = 2*(2*m+2*d+1) by ring,mul_div_mul_left _ _ two_ne_zero]
  rw [w1] at r1
  rw [w2] at r2
  rw [← sum_filter_add_sum_filter_not T P,neg_add,Real.exp_add,← sq_abs]
  calc _ = |F 0 0| * |F 0 0| := sq _
    _ ≤ _ := mul_le_mul r1 r2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

end SignLaws.Alternate
