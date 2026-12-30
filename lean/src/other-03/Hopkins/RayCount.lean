import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Countability of first-coordinate perturbations creating a resonant point

Fix the rest of the analytic phase and add a real multiple of z. On a
fixed nonreal ray the imaginary-part constraint, after division by the
unit direction, is independent of that multiple. It extends analytically
across zero and does not vanish there. Its zero set is countable, and
each radius fixes at most one perturbation.
-/

namespace Hopkins
open Filter Topology Set
open scoped ComplexConjugate

theorem countable_real_zeros {f : ℝ → ℝ} {U : Set ℝ} (hf : AnalyticOnNhd ℝ f U)
    (hc : IsPreconnected U) {x : ℝ} (hx : x ∈ U) (hn : f x ≠ 0) :
    {y | y ∈ U ∧ f y = 0}.Countable := by
  let S := {y | y ∈ U ∧ f y = 0}
  haveI : DiscreteTopology S := by
    apply discreteTopology_subtype_iff.mpr
    intro y hy
    by_contra h
    have hh : ∃ᶠ z in 𝓝[≠] y, z ∈ S :=
      frequently_iff_neBot.mpr (neBot_iff.mpr h)
    exact hn (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hc hy.1
      (hh.mono fun _ hz => hz.2) hx)
  exact countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp
    (inferInstance : TopologicalSpace.SeparableSpace S))

theorem countable_ray_shifts {g : ℂ → ℂ} {ξ : ℂ} {q : ℕ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1)) (hξ : ‖ξ‖ = 1)
    (hi : ξ.im ≠ 0) (hq : 0 < q) :
    {a : ℝ | ∃ r : ℝ, r ∈ Ioo (0:ℝ) 1 ∧
      ((r:ℂ)*ξ) * (deriv g ((r:ℂ)*ξ) + (a:ℂ)) = (q:ℂ)}.Countable := by
  let F (z : ℂ) := z * deriv g (z * ξ) - (q:ℂ) / ξ
  let f (t : ℝ) := (F t).im
  have ha : AnalyticOnNhd ℝ f (Ioo (-1) 1) := by
    intro t ht
    have ht' : (t:ℂ)*ξ ∈ Metric.ball (0:ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hξ, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      exact abs_lt.mpr ht
    have hc : AnalyticAt ℂ F (t:ℂ) :=
      (analyticAt_id.mul ((hg.deriv _ ht').comp (f := fun z : ℂ => z * ξ)
        (analyticAt_id.mul (analyticAt_const (v := ξ))))).sub (analyticAt_const (v := (q:ℂ) / ξ))
    exact (Complex.imCLM.analyticAt _).comp
      (hc.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
  have h0 : f 0 ≠ 0 := by
    have hp : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    simpa [f,F,Complex.div_im,Complex.normSq_eq_norm_sq,hξ] using mul_ne_zero hp hi
  have hz := countable_real_zeros ha isPreconnected_Ioo (by simp) h0
  let shift (r : ℝ) := -(F r).re / r
  apply (hz.image shift).mono
  rintro a ⟨r,hr,he⟩
  have hξ' : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero)
  have eq : F r = -((r:ℂ) * (a:ℂ)) := by
    unfold F
    rw [← he, mul_comm (r:ℂ) ξ, mul_assoc, mul_div_cancel_left₀ _ hξ', mul_add]
    simp
  refine ⟨r,⟨⟨(neg_one_lt_zero.trans hr.1),hr.2⟩,?_⟩,?_⟩
  · simp [f,eq]
  · simp [shift,eq,mul_div_cancel_left₀ _ hr.1.ne']

theorem countable_resonant_directions :
    {ξ : ℂ | ‖ξ‖ = 1 ∧ ξ.im ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ (ξ ^ k).im = 0}.Countable := by
  let A (k : ℕ) := (Polynomial.nthRootsFinset (k*2) (1:ℂ) : Set ℂ)
  have hA : ∀ k, (A k).Countable := fun k => (Finset.finite_toSet _).countable
  apply (countable_iUnion hA).mono
  rintro ξ ⟨hξ,_,k,hk,he⟩
  refine mem_iUnion.mpr ⟨k,(Polynomial.mem_nthRootsFinset (by omega : 0 < k*2) 1).mpr ?_⟩
  rw [pow_mul,sq]
  calc
    _ = ξ ^ k * conj (ξ ^ k) := by rw [Complex.conj_eq_iff_im.mpr he]
    _ = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hξ]; simp

theorem resonant_decomposition {z : ℂ} (hz : ‖z‖ < 1) (hi : z.im ≠ 0)
    {k : ℕ} (hk : 0 < k) (he : (z ^ k).im = 0) :
    ∃ ξ ∈ {ξ : ℂ | ‖ξ‖ = 1 ∧ ξ.im ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧ (ξ ^ j).im = 0},
      ∃ r ∈ Ioo (0:ℝ) 1, z = (r:ℂ) * ξ := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; simp at hi)
  refine ⟨z / (‖z‖ : ℂ),⟨?_,?_,k,hk,?_⟩,‖z‖,⟨h0,hz⟩,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0,div_self h0.ne']
  · rw [Complex.div_ofReal_im]
    exact div_ne_zero hi h0.ne'
  · rw [div_pow,← Complex.ofReal_pow,Complex.div_ofReal_im,he,zero_div]
  · exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr h0.ne')).symm

end Hopkins
