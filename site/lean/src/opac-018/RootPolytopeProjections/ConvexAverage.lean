import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic

/-!
# Finite convex averages and gauge bounds

These are the convex-geometric producers used by the parabolic Weyl-average
lemma.  No root-system conclusion is assumed here.
-/

namespace RootPolytopeProjections

open Set
open scoped BigOperators Pointwise

variable {E ι : Type*}
  [AddCommGroup E]
  [Module ℝ E]

theorem finite_average_mem_convexHull_range
    [Fintype ι] [Nonempty ι] (f : ι → E) :
    (∑ i : ι, ((Fintype.card ι : ℝ)⁻¹) • f i) ∈
      convexHull ℝ (Set.range f) := by
  classical
  refine (convex_convexHull ℝ (Set.range f)).sum_mem ?_ ?_ ?_
  · intro i hi
    positivity
  · simp
  · intro i hi
    exact subset_convexHull ℝ (Set.range f) (Set.mem_range_self i)

theorem gauge_le_inv_of_eq_smul_mem
    (s : Set E) {c : ℝ} (hc : 0 < c) {ω a : E}
    (ha : a ∈ s) (heq : a = c • ω) :
    gauge s ω ≤ c⁻¹ := by
  apply gauge_le_of_mem (inv_nonneg.mpr hc.le)
  refine ⟨a, ha, ?_⟩
  simp [heq, smul_smul, hc.ne']

theorem gauge_convexHull_range_le_inv_of_average_eq_smul
    [Fintype ι] [Nonempty ι]
    (f : ι → E) {c : ℝ} (hc : 0 < c) {ω : E}
    (haverage :
      (∑ i : ι, ((Fintype.card ι : ℝ)⁻¹) • f i) = c • ω) :
    gauge (convexHull ℝ (Set.range f)) ω ≤ c⁻¹ :=
  gauge_le_inv_of_eq_smul_mem _ hc
    (finite_average_mem_convexHull_range f) haverage

theorem finset_sum_mem_sum_smul_of_mem_smul
    {κ : Type*} (P : Set E) (hP : Convex ℝ P) (hzero : (0 : E) ∈ P)
    (t : Finset κ) (r : κ → ℝ) (x : κ → E)
    (hr : ∀ i ∈ t, 0 ≤ r i)
    (hx : ∀ i ∈ t, x i ∈ r i • P) :
    (∑ i ∈ t, x i) ∈ (∑ i ∈ t, r i) • P := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨0, hzero, by simp⟩
  | @insert a t ha ih =>
      have hra : 0 ≤ r a := hr a (Finset.mem_insert_self a t)
      have hrt : ∀ i ∈ t, 0 ≤ r i := fun i hi =>
        hr i (Finset.mem_insert_of_mem hi)
      have hxa : x a ∈ r a • P := hx a (Finset.mem_insert_self a t)
      have hxt : ∀ i ∈ t, x i ∈ r i • P := fun i hi =>
        hx i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        hP.add_smul hra (Finset.sum_nonneg hrt)]
      exact ⟨x a, hxa, ∑ i ∈ t, x i, ih hrt hxt, rfl⟩

end RootPolytopeProjections
