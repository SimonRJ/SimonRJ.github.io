import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Zeros of bounded functions in a half plane

An entire function that is bounded by `M` in the closed right half plane and
vanishes at given positive points is small at every other positive point.
-/
noncomputable section
open Finset Set Filter Topology Complex
namespace SignLaws.Blaschke

theorem divide {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M x : ℝ} (hM : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M)
    (hx : 0 < x) (h0 : f x = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ M) ∧
      ∀ z : ℂ, (z-x)*g z = (z+x)*f z := by
  set g : ℂ → ℂ := fun z => dslope f x z*(z+x) with hg
  have dg : Differentiable ℂ g := by
    refine Differentiable.mul ?_ (by fun_prop)
    rw [← differentiableOn_univ,differentiableOn_dslope univ_mem]
    exact hf.differentiableOn
  have eq (z : ℂ) : (z-x)*g z = (z+x)*f z := by
    have := sub_smul_dslope f (x:ℂ) z
    rw [h0,sub_zero,smul_eq_mul] at this
    rw [hg]; linear_combination (z+x)*this
  clear_value g
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  -- a bound without the right constant
  obtain ⟨K,hK⟩ : ∃ K, ∀ z ∈ Metric.closedBall (x:ℂ) x, ‖g z‖ ≤ K :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn dg.continuous.continuousOn
  have rough (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ max K (3*M) := by
    by_cases c : z ∈ Metric.closedBall (x:ℂ) x
    · exact (hK z c).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [Metric.mem_closedBall,not_le,dist_eq_norm] at c
      have e := congrArg norm (eq z)
      rw [norm_mul,norm_mul] at e
      have a : ‖z+x‖ ≤ 3*‖z-x‖ := by
        have : z+x = (z-x)+((2*x:ℝ):ℂ) := by push_cast; ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]; linarith
      have p : 0 < ‖z-x‖ := hx.trans c
      have := mul_le_mul a (hM z hz) (norm_nonneg _) (by positivity)
      rw [← e] at this
      have : ‖z-x‖*‖g z‖ ≤ ‖z-x‖*(3*M) := by linarith
      exact le_of_mul_le_mul_left this p
  refine ⟨g,dg,fun z hz => ?_,eq⟩
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real dg.diffContOnCl ?_ ?_ ?_ hz
  · refine ⟨0,by norm_num,0,?_⟩
    refine Asymptotics.IsBigO.of_bound (max K (3*M)) ?_
    refine eventually_inf_principal.mpr (Eventually.of_forall fun z hz => ?_)
    simpa using rough z (le_of_lt hz)
  · refine isBoundedUnder_of_eventually_le (a:=max K (3*M)) ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    exact rough y (by simpa using hy)
  · intro y
    have e := congrArg norm (eq (y*I))
    rw [norm_mul,norm_mul] at e
    have s : ‖(y:ℂ)*I+x‖ = ‖(y:ℂ)*I-x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq,
        normSq_apply,normSq_apply]
      simp
    have p : 0 < ‖(y:ℂ)*I-x‖ := by
      rw [norm_pos_iff]; intro h
      have := congrArg re h
      simp at this; linarith
    rw [s] at e
    rw [mul_left_cancel₀ p.ne' e]
    exact hM _ (by simp)

/-- **The bound from the zeros.** -/
theorem zeros {M a : ℝ} (ha : 0 < a) (X : Finset ℝ) (hX : ∀ x ∈ X, a ≤ x) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hM : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M) (h0 : ∀ x ∈ X, f x = 0) :
    ‖f a‖ ≤ M*Real.exp (-∑ x ∈ X, 2*a/(x+a)) := by
  classical
  induction X using Finset.induction_on generalizing f with
  | empty => simpa using hM a (by simpa using ha.le)
  | insert x X hx ih =>
    have xa := hX x (mem_insert_self _ _)
    obtain ⟨g,g1,g2,g3⟩ := divide hf hM (ha.trans_le xa) (h0 x (mem_insert_self _ _))
    have G := ih (fun y hy => hX y (mem_insert_of_mem hy)) g1 g2 fun y hy => by
      have := g3 y
      rw [h0 y (mem_insert_of_mem hy),mul_zero,mul_eq_zero] at this
      refine this.resolve_left fun h => ?_
      have : y = x := by exact_mod_cast sub_eq_zero.mp h
      exact hx (this ▸ hy)
    have e := congrArg norm (g3 a)
    have e1 : ‖(a:ℂ)-x‖ = x-a := by
      rw [← ofReal_sub,norm_real,Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (by linarith)]
    have e2 : ‖(a:ℂ)+x‖ = x+a := by
      rw [← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]; ring
    rw [norm_mul,norm_mul,e1,e2] at e
    have p : 0 < x+a := by linarith
    have q : ‖f a‖ = (x-a)/(x+a)*‖g a‖ := by field_simp; linarith
    have r : (x-a)/(x+a) ≤ Real.exp (-(2*a/(x+a))) := by
      have := Real.add_one_le_exp (-(2*a/(x+a)))
      have e : (x-a)/(x+a) = -(2*a/(x+a))+1 := by field_simp; ring
      rw [e]; exact this
    rw [q,sum_insert hx,neg_add,Real.exp_add]
    calc _ ≤ Real.exp (-(2*a/(x+a)))*(M*Real.exp (-∑ x ∈ X, 2*a/(x+a))) :=
          mul_le_mul r G (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring

end SignLaws.Blaschke
