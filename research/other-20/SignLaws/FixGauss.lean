import SignLaws.FixNormal
import SignLaws.FixWeak
import SignLaws.FixLimit
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Gaussian variables of the even cycles

The value on an even cycle is asymptotically a normal variable. The covariances are those of
even polynomials of one logistic variable.
-/
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Real RealInnerProductSpace
namespace SignLaws.Fix
open SignLaws.Long OPAC038 OPAC038.Singletons OPAC038.Tilt OPAC038.Tilt.ExactDegree

/-- The polynomial of an even cycle: the even part without the constant term of the expansion
of `G^(-k)`, where `G` is the Cauchy transform of the limit shape. The argument is measured in
the scale of the logistic law. -/
def Qp (k : ℕ) : Polynomial ℝ := ∑ l ∈ range (k+1), if Even l ∧ l ≠ 0 then
  Polynomial.C (gm k (k-l)/(Shape.al^l*√Shape.al))*Polynomial.X^l else 0

/-- **The covariance**: the covariance of `Q_k(X)` and `Q_l(X)` for a logistic variable `X`. -/
def cov (k l : ℕ) : ℝ := Ew (Qp k*Qp l) - Ew (Qp k)*Ew (Qp l)

theorem Qp_even (k : ℕ) (x : ℝ) : (Qp k).eval (-x) = (Qp k).eval x := by
  unfold Qp
  rw [Polynomial.eval_finset_sum,Polynomial.eval_finset_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h
  · simp [h.1.neg_pow]
  · simp

theorem Ew_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) : Ew (∑ i ∈ s, f i) = ∑ i ∈ s, Ew (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ew]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,Ew_add,ih]

/-- A linear combination of the polynomials. -/
def lc (S : Finset ℕ) (t : ℕ → ℝ) : Polynomial ℝ := ∑ k ∈ S, Polynomial.C (t k)*Qp k

theorem Va_lc (S : Finset ℕ) (t : ℕ → ℝ) : Va (lc S t) = ∑ k ∈ S, ∑ l ∈ S, t k*t l*cov k l := by
  have o : Ew (Polynomial.X*lc S t) = 0 := Ew_odd fun x => by
    have : (lc S t).eval (-x) = (lc S t).eval x := by
      unfold lc
      rw [Polynomial.eval_finset_sum,Polynomial.eval_finset_sum]
      exact sum_congr rfl fun k _ => by simp [Qp_even]
    rw [Polynomial.eval_mul,Polynomial.eval_mul,this]; simp
  unfold Va
  rw [o]
  have e1 : Ew ((lc S t)^2) = ∑ k ∈ S, ∑ l ∈ S, t k*t l*Ew (Qp k*Qp l) := by
    have : (lc S t)^2 = ∑ k ∈ S, ∑ l ∈ S, Polynomial.C (t k*t l)*(Qp k*Qp l) := by
      unfold lc
      rw [sq,sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [Polynomial.C_mul]; ring
    rw [this,Ew_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Ew_sum]; exact sum_congr rfl fun l _ => Ew_C _ _
  have e2 : Ew (lc S t)^2 = ∑ k ∈ S, ∑ l ∈ S, t k*t l*(Ew (Qp k)*Ew (Qp l)) := by
    unfold lc
    rw [Ew_sum,sq,sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [Ew_C,Ew_C]; ring
  rw [e1,e2,zero_pow two_ne_zero,zero_div,sub_zero,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun l _ => by unfold cov; ring

/-- The variance is a mean square. -/
theorem var_sq (g : Polynomial ℝ) : Ew (g^2) - (Ew g)^2 = Ew ((g-Polynomial.C (Ew g))^2) := by
  have : (g-Polynomial.C (Ew g))^2 = g^2+(Polynomial.C (-(2*Ew g))*g+Polynomial.C ((Ew g)^2)*1) := by
    simp only [Polynomial.C_neg,Polynomial.C_mul,Polynomial.C_pow]
    have : (Polynomial.C (2:ℝ)) = 2 := rfl
    rw [this]; ring
  rw [this,Ew_add,Ew_add,Ew_C,Ew_C,Ew_one]; ring

theorem Ew_sq_pos {q : Polynomial ℝ} (h : q ≠ 0) : 0 < Ew (q^2) := by
  have nn : ∀ x, 0 ≤ (q^2).eval x*wt x := fun x => by
    rw [Polynomial.eval_pow]; exact mul_nonneg (sq_nonneg _) (wt_pos x).le
  have i := pw_int (q^2)
  refine lt_of_le_of_ne (integral_nonneg nn) fun e => h ?_
  have z := (integral_eq_zero_iff_of_nonneg nn i).mp e.symm
  have z := Continuous.ae_eq_iff_eq volume ((q^2).continuous.mul wt_cont) continuous_const |>.mp z
  refine Polynomial.funext fun x => ?_
  have := congrFun z x
  have this : (q^2).eval x*wt x = 0 := this
  rw [Polynomial.eval_pow] at this
  rw [Polynomial.eval_zero]
  exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_right (wt_pos x).ne')

theorem Qp_coeff {k : ℕ} (hk : Even k) (k0 : k ≠ 0) : (Qp k).coeff k ≠ 0 := by
  unfold Qp
  rw [Polynomial.finset_sum_coeff,sum_eq_single k]
  · rw [if_pos ⟨hk,k0⟩,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,if_pos rfl,Nat.sub_self,gm]
    have := Shape.al_pos
    positivity
  · intro l _ h
    split_ifs
    · rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,if_neg h.symm,mul_zero]
    · exact Polynomial.coeff_zero _
  · intro h; exact absurd (self_mem_range_succ k) h

/-- **The variances are positive.** -/
theorem cov_pos {k : ℕ} (hk : Even k) (k0 : k ≠ 0) : 0 < cov k k := by
  have : cov k k = Ew ((Qp k)^2) - (Ew (Qp k))^2 := by unfold cov; rw [sq,sq]
  rw [this,var_sq]
  refine Ew_sq_pos fun h => Qp_coeff hk k0 ?_
  have := congrArg (fun q => Polynomial.coeff q k) h
  simpa [Polynomial.coeff_C,k0] using this

theorem Va_nonneg (g : Polynomial ℝ) : 0 ≤ Va g := by
  have h := (clt g).norm
  have : ‖Complex.exp ((-(Va g)/2:ℝ))‖ ≤ 1 := le_of_tendsto h (Eventually.of_forall fun n =>
    av_norm (beads n n) (fun B => Complex.exp ((st g n B:ℝ)*Complex.I)) fun B _ => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [Complex.norm_exp,Complex.ofReal_re,Real.exp_le_one_iff] at this
  linarith

/-! ### Gaussian sequences -/

/-- The variables `G k`, `k ∈ S`, are jointly normal with mean zero and the covariances `cov`. The
condition is on the joint characteristic function. -/
def Joint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : ℕ → Ω → ℝ) (S : Finset ℕ) : Prop :=
  (∀ k ∈ S, Measurable (G k)) ∧ ∀ t : ℕ → ℝ,
    ∫ ω, Complex.exp ((∑ k ∈ S, t k*G k ω : ℝ)*Complex.I) ∂P =
      Real.exp (-(∑ k ∈ S, ∑ l ∈ S, t k*t l*cov k l)/2)

/-- **Existence** of the Gaussian variables. -/
theorem joint_exists (S : Finset ℕ) : ∃ (P : Measure (S → ℝ)) (G : ℕ → (S → ℝ) → ℝ),
    IsProbabilityMeasure P ∧ Joint P G S := by
  classical
  let C : Matrix S S ℝ := fun a b => cov a b
  have sq (x : S → ℝ) : ∑ a, ∑ b, x a*x b*cov a b = Va (lc S fun k => if h : k ∈ S then x ⟨k,h⟩ else 0) := by
    rw [Va_lc,← sum_coe_sort S]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_coe_sort S]
    refine sum_congr rfl fun b _ => ?_
    rw [dif_pos a.2,dif_pos b.2]
  have psd : C.PosSemidef := by
    constructor
    · ext a b; simp only [Matrix.conjTranspose_apply,star_trivial]; change cov b a = cov a b
      unfold cov; rw [mul_comm (Qp b)]; ring
    · intro x
      have : dotProduct (star x) (C.mulVec x) = ∑ a, ∑ b, x a*x b*cov a b := by
        simp only [dotProduct,Matrix.mulVec,mul_sum,Pi.star_apply,star_trivial]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by change _*(cov a b*_) = _; ring
      rw [this,sq]; exact Va_nonneg _
  obtain ⟨M,hM⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp psd
  have cM (a b : S) : cov a b = ∑ j, M j a*M j b := by
    have := congrFun (congrFun hM a) b
    simpa [Matrix.mul_apply] using this
  refine ⟨Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1,
    fun k z => if h : k ∈ S then ∑ j, M j ⟨k,h⟩*z j else 0,inferInstance,fun k hk => ?_,fun t => ?_⟩
  · simp only [dif_pos hk]; fun_prop
  · have e (z : S → ℝ) : ∑ k ∈ S, t k*(if h : k ∈ S then ∑ j, M j ⟨k,h⟩*z j else 0) =
        ∑ j, z j*∑ a : S, t a*M j a := by
      rw [← sum_coe_sort S]
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [dif_pos a.2,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    simp_rw [e]
    have f (z : S → ℝ) : Complex.exp ((∑ j, z j*∑ a : S, t a*M j a : ℝ)*Complex.I) =
        ∏ j, Complex.exp ((z j*∑ a : S, t a*M j a : ℝ)*Complex.I) := by
      rw [← Complex.exp_sum,← sum_mul]; push_cast; rfl
    simp_rw [f]
    letI ms : ∀ _ : S, MeasureSpace ℝ := fun _ => ⟨ProbabilityTheory.gaussianReal 0 1⟩
    have fub := @integral_fintype_prod_eq_prod ℂ _ S _ (fun _ => ℝ)
      (fun j x => Complex.exp ((x*∑ a : S, t a*M j a : ℝ)*Complex.I)) ms
      (fun _ => (inferInstance : SigmaFinite (ProbabilityTheory.gaussianReal 0 1)))
    refine Eq.trans fub ?_
    clear fub
    change ∏ j : S, ∫ x : ℝ, Complex.exp ((x*∑ a : S, t a*M j a : ℝ)*Complex.I) ∂(ProbabilityTheory.gaussianReal 0 1) = _
    clear ms
    have g (s : ℝ) : ∫ x : ℝ, Complex.exp ((x*s:ℝ)*Complex.I) ∂(ProbabilityTheory.gaussianReal 0 1) =
        Complex.exp ((-(s^2)/2:ℝ)) := by
      have := ProbabilityTheory.charFun_gaussianReal (μ:=0) (v:=1) s
      rw [charFun_apply_real] at this
      refine Eq.trans ?_ (this.trans ?_)
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        beta_reduce; congr 1; push_cast; ring
      · congr 1; push_cast; ring
    simp_rw [g]
    rw [← Complex.exp_sum,Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_sum]
    congr 1
    rw [← sum_coe_sort S]
    have : ∀ a : S, ∑ l ∈ S, t a*t l*cov a l = ∑ b : S, ∑ j, t a*t b*(M j a*M j b) := fun a => by
      rw [← sum_coe_sort S]
      exact sum_congr rfl fun b _ => by rw [cM,mul_sum]
    simp_rw [this]
    have r : ∀ j, (∑ a : S, t a*M j a)^2 = ∑ a : S, ∑ b : S, t a*t b*(M j a*M j b) := fun j => by
      rw [pow_two,sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [← sum_div,sum_neg_distrib]
    congr 2
    simp_rw [r]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm

end SignLaws.Fix
