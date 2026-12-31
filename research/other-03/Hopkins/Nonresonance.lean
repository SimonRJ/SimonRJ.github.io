import Hopkins.Update
import Hopkins.Resample
import Hopkins.RayEvent
import Hopkins.RayCount

/-!
# Nonresonance for every nonreal critical point of the random series

Only the first coordinate is resampled. For a fixed nonreal ray its
exceptional replacement set is countable on every bounded sample. The
event is measurable by compact exhaustion before the Fubini step.
-/
namespace Hopkins
open MeasureTheory Filter Set

theorem model_ae_avoid_ray [Palette] {q : ℕ} {ξ : ℂ}
    (hq : 0 < q) (hξ : ‖ξ‖ = 1) (hi : ξ.im ≠ 0) :
    ∀ᵐ ω ∂model, ω ∉ RayEvent q ξ := by
  apply ae_of_swap 1 (measurableSet_rayEvent q hξ)
  filter_upwards [ae_boundedX] with ω hω
  let shift := fun b : ℝ => b - exponentialX ω 1
  have inj : Function.Injective shift := fun _ _ he => sub_left_inj.mp he
  have hc := countable_moved_preimage ω 1
    ((countable_ray_shifts hω.analytic hξ hi hq).preimage inj)
  apply hc.mono
  rintro u ⟨hu,he⟩
  obtain ⟨r,hr,heq⟩ := (mem_rayEvent (bounded_update hω u) q ξ).mp he
  have hz : ‖(r : ℂ)*ξ‖ < 1 := by
    simpa only [norm_mul,hξ,mul_one,Complex.norm_real,Real.norm_of_nonneg hr.1.le] using hr.2
  rw [deriv_update hω u hz] at heq
  exact ⟨hu,r,hr,heq⟩

/-- Simultaneously for every positive integer ratio and every interior
nonreal critical root, no strictly positive power is real. -/
theorem model_ae_nonresonant [Palette] :
    ∀ᵐ ω ∂model, ∀ q : ℕ, 0 < q → ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv (limitPhase (exponentialX ω) 1) z = (q:ℂ) →
      z.im ≠ 0 → ∀ k : ℕ, 0 < k → (z ^ k).im ≠ 0 := by
  apply ae_all_iff.mpr
  intro q
  by_cases hq : 0 < q
  · have avoid : ∀ᵐ ω ∂model,
        ∀ ξ ∈ {ξ : ℂ | ‖ξ‖ = 1 ∧ ξ.im ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ (ξ ^ k).im = 0},
        ω ∉ RayEvent q ξ :=
      (ae_ball_iff countable_resonant_directions).mpr
        (fun _ hξ => model_ae_avoid_ray hq hξ.1 hξ.2.1)
    filter_upwards [avoid,ae_boundedX] with ω hω hb
    intro _ z hz he hi k hk hreal
    obtain ⟨ξ,hξ,r,hr,rfl⟩ :=
      resonant_decomposition (mem_ball_zero_iff.mp hz) hi hk hreal
    exact hω ξ hξ ((mem_rayEvent hb q ξ).mpr ⟨r,hr,he⟩)
  · exact Eventually.of_forall fun _ hp => (hq hp).elim

end Hopkins
