import Hopkins.SimpleCount
import Hopkins.Update
import Hopkins.Resample
import Hopkins.SimpleEvent

/-!
# Simplicity of the critical roots for the random series

The exceptional event is measurable. Resampling the first coordinate fixes
the second derivative. Countable exceptional sections are therefore null,
and the result holds simultaneously at every positive integer ratio.
-/
namespace Hopkins
open Filter Topology MeasureTheory Set

theorem countable_multiple_section [Palette] {q : ℕ} (hq : 0 < q)
    {ω : ℕ → ℝ} (hω : BoundedX ω) :
    {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ swapX ω 1 u ∈ MultipleEvent q}.Countable := by
  have hc := countable_multiple_shifts hω.analytic hq
  apply Set.Countable.mono _ (countable_moved_preimage ω 1 (hc.image (fun a => a + exponentialX ω 1)))
  rintro u ⟨hu,he⟩
  obtain ⟨z,hz,hd,hd'⟩ := (mem_multipleEvent (bounded_update hω u) q).mp he
  have hn : ‖z‖ < 1 := by simpa using hz
  rw [deriv_update hω u hn] at hd
  rw [deriv2_update hω u hn] at hd'
  exact ⟨hu, movedX ω 1 u - exponentialX ω 1, ⟨z,hz,hd,hd'⟩, sub_add_cancel _ _⟩

theorem model_ae_no_multiple [Palette] {q : ℕ} (hq : 0 < q) :
    ∀ᵐ ω ∂model, ω ∉ MultipleEvent q :=
  ae_of_swap 1 (measurableSet_multipleEvent q)
    (ae_boundedX.mono fun _ hω => countable_multiple_section hq hω)

theorem model_ae_simple [Palette] :
    ∀ᵐ ω ∂model, ∀ q : ℕ, 0 < q → ∀ z ∈ Metric.ball (0 : ℂ) 1,
      z * deriv (limitPhase (exponentialX ω) 1) z = (q : ℂ) →
      deriv (fun w => w * deriv (limitPhase (exponentialX ω) 1) w) z ≠ 0 := by
  apply ae_all_iff.mpr
  intro q
  by_cases hq : 0 < q
  · filter_upwards [ae_boundedX, model_ae_no_multiple hq] with ω hω hn
    intro _ z hz he hd
    exact hn ((mem_multipleEvent hω q).mpr
      ⟨z,hz,he,(multiple_critical_iff (hω.analytic z hz) hq he).mp hd⟩)
  · exact Eventually.of_forall fun _ h => (hq h).elim

end Hopkins
