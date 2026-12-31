import Reduction
import Mathlib.MeasureTheory.Measure.Real

/-!
# Uniform sampling of columns

Each multiplicity profile in `columns n` has probability `1 / p n`.
Since the verified list has no repetitions, a Boolean selection of columns
has probability equal to the length of the filtered list divided by `p n`.
-/

namespace Hopkins

open MeasureTheory OPAC038 OPAC038.Singletons OPAC038.Reduction

/-- There is always a partition consisting entirely of singleton parts. -/
theorem p_pos (n : ℕ) : 0 < p n := by
  cases n with
  | zero => decide
  | succ n =>
    have h := atLeast_count (n + 1) (n + 1) (Nat.succ_pos _) le_rfl
    rw [Nat.sub_self] at h
    have hle := List.length_filter_le (atLeast (n + 1)) (columns (n + 1))
    rw [h] at hle
    exact lt_of_lt_of_le (show 0 < p 0 by decide) hle

/-- A random multiplicity profile supported almost surely on the columns
of degree `n`, with equal mass on every column. -/
def UniformColumn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (Z : Ω → ℕ → ℕ) : Prop :=
  (∀ᵐ ω ∂μ, Z ω ∈ columns n) ∧
    ∀ f ∈ columns n, MeasurableSet {ω | Z ω = f} ∧ μ.real {ω | Z ω = f} = 1 / (p n : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {Z : Ω → ℕ → ℕ}

/-- Count a Boolean selection of columns by adding its singleton probabilities. -/
theorem uniform_count (hu : UniformColumn μ n Z) (b : (ℕ → ℕ) → Bool) :
    μ.real {ω | b (Z ω) = true} = (((columns n).filter b).length : ℝ) / (p n : ℝ) := by
  classical
  let S := ((columns n).filter b).toFinset
  have hsub (f : ℕ → ℕ) (hf : f ∈ S) : f ∈ columns n :=
    (List.mem_filter.mp (List.mem_toFinset.mp hf)).1
  have hm (f : ℕ → ℕ) (hf : f ∈ S) : MeasurableSet (Z ⁻¹' {f}) :=
    (hu.2 f (hsub f hf)).1
  have hcard : S.card = ((columns n).filter b).length :=
    List.toFinset_card_of_nodup ((columns_nd n).filter b)
  calc
    μ.real {ω | b (Z ω) = true} = μ.real (Z ⁻¹' (S : Set (ℕ → ℕ))) := by
      apply measureReal_congr
      filter_upwards [hu.1] with ω hω
      change (b (Z ω) = true) = (Z ω ∈ S)
      simp only [S, List.mem_toFinset, List.mem_filter, hω, true_and]
    _ = ∑ f ∈ S, μ.real (Z ⁻¹' {f}) :=
      (sum_measureReal_preimage_singleton S hm).symm
    _ = ∑ _f ∈ S, 1 / (p n : ℝ) :=
      Finset.sum_congr rfl (fun f hf => (hu.2 f (hsub f hf)).2)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_div_assoc, mul_one]

/-- Probability of a strictly negative Frobenius coefficient for a uniform column. -/
theorem uniform_neg (hu : UniformColumn μ n Z) (row : List ℕ) :
    μ.real {ω | Character.value n row (Z ω) < 0} = (negCount n row : ℝ) / (p n : ℝ) := by
  simpa only [Character.negative, decide_eq_true_eq, negCount] using
    uniform_count hu (Character.negative n row)

end Hopkins
