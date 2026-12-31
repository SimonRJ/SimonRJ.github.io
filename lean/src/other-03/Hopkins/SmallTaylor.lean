import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp

/-!
# Uniform polynomial approximation on a small disk

The analytic divided difference at the centre is bounded by 2K/δ on
the outer circle. The maximum modulus principle extends that bound to
the closed disk. Iterating loses a factor of two per degree but requires
no rearrangement of the power series.
-/

namespace Hopkins
open Filter Topology Set Metric Polynomial

private theorem slope_analytic {g : ℂ → ℂ} {z : ℂ} {δ : ℝ}
    (ha : AnalyticOnNhd ℂ g (closedBall z δ)) :
    AnalyticOnNhd ℂ (dslope g z) (closedBall z δ) := by
  intro x hx
  by_cases he : x = z
  · subst x
    obtain ⟨p,hp⟩ := ha z hx
    exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
  · have he' : ∀ᶠ u in 𝓝 x, DifferentiableAt ℂ (dslope g z) u := by
      filter_upwards [(ha _ hx).eventually_analyticAt,continuousAt_id.eventually_ne he] with u hu h
      exact (differentiableAt_dslope_of_ne h).mpr hu.differentiableAt
    have hd : DifferentiableOn ℂ (dslope g z) {u | DifferentiableAt ℂ (dslope g z) u} :=
      fun _ h => DifferentiableAt.differentiableWithinAt h
    exact hd.analyticAt he'

private theorem slope_bound {g : ℂ → ℂ} {z : ℂ} {δ K : ℝ} (hδ : 0 < δ)
    (ha : AnalyticOnNhd ℂ (dslope g z) (closedBall z δ))
    (hb : ∀ x ∈ closedBall z δ, ‖g x‖ ≤ K) :
    ∀ x ∈ closedBall z δ, ‖dslope g z x‖ ≤ 2*K/δ := by
  have hc : DiffContOnCl ℂ (dslope g z) (closedBall z δ) :=
    (ha.differentiableOn.mono isClosed_closedBall.closure_subset).diffContOnCl
  intro x hx
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hc _ (subset_closure hx)
  intro y hy
  have hs := frontier_closedBall_subset_sphere hy
  have he : ‖y-z‖ = δ := by rw [← dist_eq_norm]; exact mem_sphere.mp hs
  rw [le_div_iff₀ hδ,mul_comm,← he,← norm_mul,← smul_eq_mul,sub_smul_dslope,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb y (sphere_subset_closedBall hs))
    (hb z (mem_closedBall_self hδ.le)))

theorem small_taylor {g : ℂ → ℂ} {z : ℂ} {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (ha : AnalyticOnNhd ℂ g (closedBall z δ)) (hb : ∀ x ∈ closedBall z δ, ‖g x‖ ≤ K)
    (n : ℕ) : ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
      ∀ x ∈ closedBall z (δ/4096), ‖g x - P.eval x‖ ≤ 2*K*(1/2048:ℝ)^n := by
  induction n generalizing g K with
  | zero =>
    refine ⟨C (g z),by simp,?_⟩
    intro x hx
    rw [eval_C,pow_zero,mul_one,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (hb x (closedBall_subset_closedBall (by linarith) hx))
      (hb z (mem_closedBall_self hδ.le)))
  | succ n ih =>
    have hs := slope_analytic ha
    have hsb := slope_bound hδ hs hb
    obtain ⟨P,hP,herr⟩ := ih (by positivity : 0 < 2*K/δ) hs hsb
    refine ⟨C (g z) + (X - C z) * P, (natDegree_add_le _ _).trans ?_,?_⟩
    · rw [natDegree_C]
      apply max_le (Nat.zero_le _)
      apply natDegree_mul_le.trans
      rw [natDegree_X_sub_C]
      omega
    · intro x hx
      have hdiff : g x - (C (g z) + (X - C z) * P).eval x =
          (x-z) * (dslope g z x - P.eval x) := by
        have hsl : (x-z) * dslope g z x = g x - g z := sub_smul_dslope g z x
        rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C,mul_sub,
          hsl,sub_add_eq_sub_sub]
      have hd : ‖x-z‖ ≤ δ/4096 := by rwa [← dist_eq_norm,← mem_closedBall]
      rw [hdiff,norm_mul]
      calc
        _ ≤ δ / 4096 * (2*(2*K/δ)*(1/2048:ℝ)^n) :=
          mul_le_mul hd (herr _ hx) (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_succ]; field_simp; ring

end Hopkins
