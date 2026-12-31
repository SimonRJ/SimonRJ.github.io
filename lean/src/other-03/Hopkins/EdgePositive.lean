import Hopkins.PositiveFluctuation
import Hopkins.Probability

/-!
A uniform eventual lower bound passes to the event of infinitely many
occurrences. No independence between these events is required.
-/
namespace Hopkins
open Filter MeasureTheory Set

theorem measureReal_frequently_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ℕ → Set Ω} {b : ℝ}
    (hm : ∀ n, MeasurableSet (E n))
    (hs : MeasurableSet {ω | ∃ᶠ n in atTop, ω ∈ E n})
    (hl : ∀ᶠ n in atTop, b ≤ μ.real (E n)) :
    b ≤ μ.real {ω | ∃ᶠ n in atTop, ω ∈ E n} := by
  let S := {ω | ∃ᶠ n in atTop, ω ∈ E n}
  by_contra! ht
  have h : 1 - b < μ.real Sᶜ := by
    rw [measureReal_compl hs,measureReal_univ_eq_one]
    exact sub_lt_sub_left ht 1
  have ev : ∀ᶠ n in atTop, 1-b < μ.real (E n)ᶜ :=
    eventual_lower (E := fun n => (E n)ᶜ) h
      (Eventually.of_forall fun _ he => not_frequently.mp he)
  obtain ⟨n,hn,hb⟩ := (hl.and ev).exists
  rw [measureReal_compl (hm n),measureReal_univ_eq_one] at hb
  linarith only [hn,hb]

end Hopkins
