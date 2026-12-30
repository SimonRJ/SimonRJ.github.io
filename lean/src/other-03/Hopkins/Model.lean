import Hopkins.ModelTail
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure

/-!
# A probability space for the limiting multiplicities

Use independent uniform coordinates on (0,1]. The negative logarithm
transforms them into independent mean-one exponentials. Extending the
transformation by zero gives nonnegative values at every sample point.
-/

noncomputable section
namespace Hopkins
open MeasureTheory Real Set

/-- Exponential transform, extended by zero off the unit interval. -/
def expQuantile (x : ℝ) : ℝ := if 0 < x ∧ x ≤ 1 then -log x else 0

theorem expQuantile_nonneg (x : ℝ) : 0 ≤ expQuantile x := by
  unfold expQuantile
  split
  · next h => exact neg_nonneg.mpr (Real.log_nonpos h.1.le h.2)
  · exact le_rfl

private theorem expQuantile_tail_pos {a : ℝ} (ha : 0 < a) :
    expQuantile ⁻¹' Ici a = Ioc 0 (exp (-a)) := by
  ext x
  change a ≤ expQuantile x ↔ 0 < x ∧ x ≤ exp (-a)
  constructor
  · intro hx
    unfold expQuantile at hx
    split at hx
    · next h => exact ⟨h.1, (Real.log_le_iff_le_exp h.1).mp (le_neg.mp hx)⟩
    · exact False.elim (not_le.mpr ha hx)
  · rintro ⟨hx, he⟩
    have hx' := he.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))
    rw [expQuantile, if_pos ⟨hx, hx'⟩, le_neg]
    exact (Real.log_le_iff_le_exp hx).mpr he

theorem measurable_expQuantile : Measurable expQuantile := by
  apply measurable_of_Ici
  intro a
  rcases le_or_gt a 0 with ha | ha
  · have hu : expQuantile ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun x => ha.trans (expQuantile_nonneg x)
    rw [hu]
    exact MeasurableSet.univ
  · rw [expQuantile_tail_pos ha]
    exact measurableSet_Ioc

/-- Independent mean-one exponential coordinates for the model below. -/
def exponentialX (ω : ℕ → ℝ) (k : ℕ) := expQuantile (ω k)

theorem measurable_exponentialX (k : ℕ) : Measurable (fun ω => exponentialX ω k) :=
  measurable_expQuantile.comp (measurable_pi_apply k)

/-- Uniform probability measure on (0,1]. -/
def uniform01 : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform01 := by
  constructor
  rw [uniform01, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

theorem uniform01_tail {a : ℝ} (ha : 0 ≤ a) :
    uniform01.real (expQuantile ⁻¹' Ici a) = exp (-a) := by
  rcases ha.eq_or_lt with rfl | ha
  · have hu : expQuantile ⁻¹' Ici 0 = univ := eq_univ_of_forall expQuantile_nonneg
    simp [hu]
  · have hs : Ioc 0 (exp (-a)) ⊆ Ioc 0 1 :=
      Ioc_subset_Ioc le_rfl (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))
    rw [expQuantile_tail_pos ha, Measure.real, uniform01, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hs, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Countable product of uniform measures on (0,1]. -/
def model : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => uniform01)

instance : IsProbabilityMeasure model := by
  unfold model
  infer_instance

/-- The limiting normalized multiplicities have independent exponential
laws with rates equal to the positive part sizes. -/
theorem model_law : ExpLaw model (fun ω k => exponentialX ω k / k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact ((measurable_exponentialX (t.1 + 1)).div_const ((t.1 + 1 : ℕ) : ℝ))
      measurableSet_Ici
  · intro ω k _
    exact div_nonneg (expQuantile_nonneg _) (Nat.cast_nonneg _)
  intro S hS a ha
  let T (k : ℕ) := expQuantile ⁻¹' Ici ((k : ℝ) * a k)
  have hT (k : ℕ) (_ : k ∈ S) : MeasurableSet (T k) :=
    measurable_expQuantile measurableSet_Ici
  have he : {ω | ∀ k ∈ S, a k ≤ exponentialX ω k / k} = Set.pi (S : Set ℕ) T := by
    ext ω
    rw [Set.mem_setOf_eq, Set.mem_pi]
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hS k hk
    rw [le_div_iff₀ hk', mul_comm]
    rfl
  rw [he, Measure.real, model, Measure.infinitePi_pi _ hT, ENNReal.toReal_prod,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun k hk =>
    uniform01_tail (mul_nonneg (Nat.cast_nonneg k) (ha k hk))

open Filter Topology in
theorem model_ae_tendsto_zero :
    ∀ᵐ ω ∂model, Tendsto (fun k => exponentialX ω k / k) atTop (𝓝 0) :=
  model_law.ae_tendsto_zero

end Hopkins
