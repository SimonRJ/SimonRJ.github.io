import Hopkins.Tests
import Hopkins.Rectangles

/-!
# Finite conjunctions of rational threshold tests

Several tests can refer to one coordinate. Their conjunction on a nonnegative
sequence is equivalent to the largest of their thresholds and zero. Thus
the joint survival limits suffice even with repeated indices, negative
thresholds and an empty set of tests.
-/

namespace Hopkins

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of nonnegative coordinates with independent exponential
distributions of rates `k` for positive `k`, given by its joint tails. -/
def ExpLaw (μ : Measure Ω) (X : Ω → ℕ → ℝ) : Prop :=
  (∀ t : Test, MeasurableSet {ω | Pass (X ω) t}) ∧
  (∀ ω k, 0 < k → 0 ≤ X ω k) ∧
  ∀ (S : Finset ℕ) (_ : ∀ k ∈ S, 0 < k) (a : ℕ → ℝ) (_ : ∀ k ∈ S, 0 ≤ a k),
    μ.real {ω | ∀ k ∈ S, a k ≤ X ω k} = Real.exp (-(∑ k ∈ S, (k : ℝ) * a k))

/-- A single rectangle works for all nonnegative sequences. -/
theorem tests_rectangle (s : Finset Test) :
    ∃ (S : Finset ℕ) (a : ℕ → ℝ), (∀ k ∈ S, 0 < k) ∧ (∀ k ∈ S, 0 ≤ a k) ∧
      ∀ (x : ℕ → ℝ), (∀ k, 0 < k → 0 ≤ x k) →
        ((∀ t ∈ s, Pass x t) ↔ ∀ k ∈ S, a k ≤ x k) := by
  let S := s.image (fun t => t.1 + 1)
  let B (k : ℕ) := insert (0 : ℝ)
    ((s.filter (fun t => t.1 + 1 = k)).image (fun t => (t.2 : ℝ)))
  have hzero (k : ℕ) : 0 ∈ B k := Finset.mem_insert_self _ _
  let a (k : ℕ) := (B k).max' ⟨0, hzero k⟩
  have hS : ∀ k ∈ S, 0 < k := by
    intro k hk
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
    exact Nat.succ_pos _
  refine ⟨S, a, hS, fun k _ => Finset.le_max' (B k) _ (hzero k), ?_⟩
  intro x hx
  constructor
  · intro ht k hk
    apply Finset.max'_le
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hx k (hS k hk)
    obtain ⟨t, htk, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hts, rfl⟩ := Finset.mem_filter.mp htk
    exact ht t hts
  · intro ha t ht
    have hk : t.1 + 1 ∈ S := Finset.mem_image.mpr ⟨t, ht, rfl⟩
    have hc : (t.2 : ℝ) ∈ B (t.1 + 1) :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩, rfl⟩))
    exact (Finset.le_max' _ _ hc).trans (ha _ hk)

/-- Every finite conjunction of tests has the prescribed limit. -/
theorem test_law {μ : Measure Ω} {X : Ω → ℕ → ℝ} {α : ℝ}
    (hα : 0 < α) (hr : PartitionRatio α) (hx : ExpLaw μ X) (s : Finset Test) :
    Tendsto (fun n => columnMass n (fun f => ∀ t ∈ s, Pass (normalized α n f) t))
      atTop (𝓝 (μ.real {ω | ∀ t ∈ s, Pass (X ω) t})) := by
  obtain ⟨S, a, hS, ha, he⟩ := tests_rectangle s
  have heq : {ω | ∀ t ∈ s, Pass (X ω) t} = {ω | ∀ k ∈ S, a k ≤ X ω k} :=
    Set.ext fun ω => he (X ω) (hx.2.1 ω)
  rw [heq, hx.2.2 S hS a ha]
  apply (joint_survival_limit hα hr hS ha).congr'
  filter_upwards with n
  apply columnMass_congr
  intro f
  exact (he _ (fun k _ => div_nonneg (Nat.cast_nonneg _) (div_nonneg
    (Real.sqrt_nonneg _) hα.le))).symm

end Hopkins
