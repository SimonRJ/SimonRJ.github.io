import Hopkins.Perturb
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Resampling the first exponential variable

The power series changes by a single linear term. Both derivative
identities below are proved on the open unit disk of the actual series.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory

def BoundedX (ω : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ k : ℕ, ‖exponentialX ω k / k‖ ≤ C

theorem ae_boundedX : ∀ᵐ ω ∂model, BoundedX ω := model_law.ae_phase_bound

variable {ω : ℕ → ℝ}

theorem bounded_update (h : BoundedX ω) (u : ℝ) : BoundedX (Function.update ω 1 u) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨max C ‖expQuantile u‖,?_⟩
  intro k
  by_cases hk : k = 1
  · subst k
    simp [exponentialX]
  · simpa only [exponentialX,Function.update_of_ne hk] using
      (hC k).trans (le_max_left C ‖expQuantile u‖)

theorem BoundedX.analytic (h : BoundedX ω) :
    AnalyticOnNhd ℂ (limitPhase (exponentialX ω) 1) (Metric.ball (0:ℂ) 1) :=
  let ⟨_,hC⟩ := h
  limitPhase_analytic hC 1

theorem phase_update (h : BoundedX ω) (u : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    limitPhase (exponentialX (Function.update ω 1 u)) 1 z =
    limitPhase (exponentialX ω) 1 z + ((expQuantile u - exponentialX ω 1 : ℝ) : ℂ) * z := by
  obtain ⟨C,hC⟩ := h
  let a := limitCoeff (exponentialX ω) 1
  have hs : Summable (fun k => (a k : ℂ) * z ^ k) := by
    apply ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left (|C| + 1)).of_norm_bounded
    intro k
    rw [norm_mul, Complex.norm_real, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) k)
    by_cases hk : k = 0
    · simp [a,limitCoeff,hk]; positivity
    rw [show a k = exponentialX ω k / k - 1 / k by simp [a,limitCoeff,hk,sub_div]]
    apply (norm_sub_le _ _).trans
    apply add_le_add ((hC k).trans (le_abs_self C))
    have hp := Nat.one_le_cast (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hk)
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le zero_lt_one hp |>.trans (by simp)
  let d := ((expQuantile u - exponentialX ω 1 : ℝ) : ℂ) * z
  have hsum := hs.hasSum.add (hasSum_ite_eq (1 : ℕ) d)
  apply Eq.trans _ hsum.tsum_eq
  apply tsum_congr
  intro k
  by_cases hk : k = 1
  · subst k
    simp [a,d,limitCoeff,exponentialX]
    ring
  · simp [a,hk,Ne.symm hk,limitCoeff,exponentialX]

theorem deriv_update (h : BoundedX ω) (u : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (limitPhase (exponentialX (Function.update ω 1 u)) 1) z =
      deriv (limitPhase (exponentialX ω) 1) z + ((expQuantile u - exponentialX ω 1 : ℝ) : ℂ) := by
  let d := ((expQuantile u - exponentialX ω 1 : ℝ) : ℂ)
  have e : limitPhase (exponentialX (Function.update ω 1 u)) 1 =ᶠ[𝓝 z]
      fun w => limitPhase (exponentialX ω) 1 w + d * w :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ hw =>
      phase_update h u hw
  have ha := (h.analytic z (by simpa using hz)).differentiableAt.hasDerivAt
  rw [e.deriv_eq, (ha.add ((hasDerivAt_id' z).const_mul d)).deriv, mul_one]

theorem deriv2_update (h : BoundedX ω) (u : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (deriv (limitPhase (exponentialX (Function.update ω 1 u)) 1)) z =
      deriv (deriv (limitPhase (exponentialX ω) 1)) z := by
  have e : deriv (limitPhase (exponentialX (Function.update ω 1 u)) 1) =ᶠ[𝓝 z]
      fun w => deriv (limitPhase (exponentialX ω) 1) w +
        ((expQuantile u - exponentialX ω 1 : ℝ) : ℂ) :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hz)).mono fun _ hw =>
      deriv_update h u hw
  rw [e.deriv_eq, deriv_add_const]

end Hopkins
