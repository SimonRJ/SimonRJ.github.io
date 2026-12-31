import Hopkins.RayEvent

/-!
# Measurable detection of degenerate critical points

On z g′(z) = q the expression z² g″(z) + q equals
z times the derivative of the critical equation.
-/
noncomputable section
namespace Hopkins
open Set Filter Topology MeasureTheory

theorem measurable_phase_second_eval [Palette] {z : ℂ} (hz : ‖z‖ < 1) :
    Measurable (boundedSamples.indicator
      (fun ω => deriv (deriv (limitPhase (exponentialX ω) 1)) z)) := by
  apply measurable_restricted_deriv (g := fun ω => deriv (limitPhase (exponentialX ω) 1))
    (fun _ hw => measurable_phase_deriv_eval hw) _ hz
  rintro ω ⟨C,hC⟩
  exact (limitPhase_analytic hC _).deriv

def MultipleEvent [Palette] (q : ℕ) : Set (ℕ → ℝ) :=
  boundedSamples ∩ {ω | ∃ z ∈ Metric.ball (0 : ℂ) 1,
    z * deriv (limitPhase (exponentialX ω) 1) z = (q : ℂ) ∧
    z ^ 2 * deriv (deriv (limitPhase (exponentialX ω) 1)) z + (q : ℂ) = 0}

theorem mem_multipleEvent [Palette] {ω : ℕ → ℝ} (hω : ∃ C : ℝ, ∀ k : ℕ, ‖exponentialX ω k / k‖ ≤ C)
    (q : ℕ) :
    ω ∈ MultipleEvent q ↔ ∃ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv (limitPhase (exponentialX ω) 1) z = (q : ℂ) ∧
      z ^ 2 * deriv (deriv (limitPhase (exponentialX ω) 1)) z + (q : ℂ) = 0 :=
  ⟨fun h => h.2,fun h => ⟨hω,h⟩⟩

theorem measurableSet_multipleEvent [Palette] (q : ℕ) : MeasurableSet (MultipleEvent q) := by
  let F (ω : ℕ → ℝ) (z : ℂ) :=
    ‖z * boundedSamples.indicator
      (fun u => deriv (limitPhase (exponentialX u) 1) z) ω - q‖ +
    ‖z ^ 2 * boundedSamples.indicator
      (fun u => deriv (deriv (limitPhase (exponentialX u) 1)) z) ω + q‖
  have hmeas : MeasurableSet {ω | ∃ z ∈ Metric.ball (0 : ℂ) 1, F ω z = 0} := by
    apply measurableSet_parameter_zero (sigmaCompact_open Metric.isOpen_ball) F
      (fun _ _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    · intro ω
      by_cases hω : ω ∈ boundedSamples
      · simp only [F,indicator_of_mem hω]
        obtain ⟨C,hC⟩ := hω
        have hd := (limitPhase_analytic hC 1).deriv
        exact ((continuousOn_id.mul hd.continuousOn).sub continuousOn_const).norm.add
          (((continuousOn_id.pow 2).mul hd.deriv.continuousOn).add continuousOn_const).norm
      · simp only [F,indicator_of_not_mem hω,mul_zero]
        exact continuousOn_const
    · intro z hz
      have hz' := mem_ball_zero_iff.mp hz
      exact ((((measurable_phase_deriv_eval hz').const_mul _).sub_const _).norm).add
        (((measurable_phase_second_eval hz').const_mul _).add_const _).norm
  apply (measurableSet_boundedSamples.inter hmeas).congr
  ext ω
  by_cases hω : ω ∈ boundedSamples
  · simp only [MultipleEvent,mem_inter_iff,mem_setOf_eq,F,indicator_of_mem hω,
      add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _),norm_eq_zero,sub_eq_zero]
  · simp [MultipleEvent,hω]

end Hopkins
