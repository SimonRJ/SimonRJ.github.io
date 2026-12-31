import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Dyadic meshes in the boundary oscillation argument.

The single-angle small-ball estimate is an input. Dependence between angles
and dependence between different dyadic scales are both allowed.
-/

namespace Hopkins
open MeasureTheory Filter

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Union bound for a mesh of size at most C N at one scale. -/
theorem finite_mesh_measure_le {C D N : ℝ} (hN : 0 < N) (hD : 0 ≤ D)
    {A : Finset ι} {bad : ι → Set Ω} (hA : (A.card : ℝ) ≤ C * N)
    (hp : ∀ a ∈ A, μ.real (bad a) ≤ D / N ^ 2) :
    μ.real (⋃ a ∈ A, bad a) ≤ C * D / N := by
  calc
    μ.real (⋃ a ∈ A, bad a) ≤ ∑ a ∈ A, μ.real (bad a) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ A, D / N ^ 2 := Finset.sum_le_sum hp
    _ = (A.card : ℝ) * (D / N ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * N * (D / N ^ 2) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = C * D / N := by
      field_simp
      ring

/-- A finite initial segment of scales can be ignored in both estimates. -/
theorem dyadic_mesh_summable {C D : ℝ} (hD : 0 ≤ D)
    {A : ℕ → Finset ι} {bad : ℕ → ι → Set Ω}
    (hA : ∀ᶠ j in atTop, ((A j).card : ℝ) ≤ C * 2 ^ j)
    (hp : ∀ᶠ j in atTop, ∀ a ∈ A j, μ.real (bad j a) ≤ D / (2 ^ j) ^ 2) :
    Summable (fun j => μ.real (⋃ a ∈ A j, bad j a)) := by
  have hg : Summable (fun j : ℕ => C * D / (2 : ℝ) ^ j) := by
    simpa only [div_eq_mul_inv, one_mul, inv_pow] using
      summable_geometric_two.mul_left (C * D)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hA.and hp)
  apply (summable_nat_add_iff k).1
  refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun j => ?_)
    ((summable_nat_add_iff k).2 hg)
  obtain ⟨hcard, hpoint⟩ := hk (j + k) (Nat.le_add_left k j)
  exact finite_mesh_measure_le (by positivity) hD hcard hpoint

variable [IsProbabilityMeasure μ]

/-- Almost surely, at every sufficiently large dyadic scale, no point of the
mesh has the bad event. The pointwise bound is uniform over that scale's mesh. -/
theorem ae_eventually_no_bad_mesh {C D : ℝ} (hD : 0 ≤ D)
    {A : ℕ → Finset ι} {bad : ℕ → ι → Set Ω}
    (hA : ∀ᶠ j in atTop, ((A j).card : ℝ) ≤ C * 2 ^ j)
    (hp : ∀ᶠ j in atTop, ∀ a ∈ A j, μ.real (bad j a) ≤ D / (2 ^ j) ^ 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ a ∈ A j, ω ∉ bad j a := by
  let B (j : ℕ) := ⋃ a ∈ A j, bad j a
  have hs : Summable (fun j => μ.real (B j)) := dyadic_mesh_summable hD hA hp
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  have hf (j : ℕ) : ENNReal.ofReal (μ.real (B j)) = μ (B j) := ofReal_measureReal
  simp_rw [hf] at he
  have hb : (∑' j, μ (B j)) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_not_mem hb] with ω hω
  filter_upwards [hω] with j hj
  exact fun a ha hw => hj (Set.mem_iUnion₂.mpr ⟨a, ha, hw⟩)

/-- The scale identities encode s = √N and the positive threshold t = N^(-11/20).
In dimension 40, the volume bound at radius s t is proportional to N^(-2). -/
theorem mesh_box_exponent {K N s t : ℝ} (hN : 0 < N)
    (hs : s ^ 2 = N) (ht : t ^ 20 = 1 / N ^ 11) :
    K * (2 * (s * t)) ^ 40 = (K * 2 ^ 40) / N ^ 2 := by
  have hs' : s ^ 40 = N ^ 20 := by rw [← hs, ← pow_mul]
  have ht' : t ^ 40 = (1 / N ^ 11) ^ 2 := by rw [← ht, ← pow_mul]
  rw [mul_pow, mul_pow, hs', ht']
  field_simp
  ring

/-- Assuming the uniform probability bound for boxes of the normalized
40-dimensional vector, at least one real increment exceeds the threshold
in absolute value at every mesh point, eventually almost surely. -/
theorem ae_dyadic_increment {C K : ℝ} (hK : 0 ≤ K)
    {A : ℕ → Finset ι} {Δ : ℕ → ι → Fin 40 → Ω → ℝ} {s t : ℕ → ℝ}
    (hA : ∀ᶠ j in atTop, ((A j).card : ℝ) ≤ C * 2 ^ j)
    (hs : ∀ j, 0 < s j ∧ (s j) ^ 2 = 2 ^ j)
    (ht : ∀ j, 0 < t j ∧ (t j) ^ 20 = 1 / (2 ^ j) ^ 11)
    (hbox : ∀ᶠ j in atTop, ∀ a ∈ A j, ∀ r : ℝ, 0 < r →
      μ.real {ω | ∀ i, |s j * Δ j a i ω| ≤ r} ≤ K * (2 * r) ^ 40) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ a ∈ A j, ∃ i, t j < |Δ j a i ω| := by
  let bad (j : ℕ) (a : ι) := {ω | ∀ i, |s j * Δ j a i ω| ≤ s j * t j}
  have hp : ∀ᶠ j in atTop, ∀ a ∈ A j,
      μ.real (bad j a) ≤ (K * 2 ^ 40) / (2 ^ j) ^ 2 := by
    filter_upwards [hbox] with j hj
    intro a ha
    exact (hj a ha _ (mul_pos (hs j).1 (ht j).1)).trans_eq
      (mesh_box_exponent (by positivity) (hs j).2 (ht j).2)
  filter_upwards [ae_eventually_no_bad_mesh (by positivity) hA hp] with ω hω
  filter_upwards [hω] with j hj
  intro a ha
  by_contra! h
  apply hj a ha
  intro i
  rw [abs_mul, abs_of_pos (hs j).1]
  exact mul_le_mul_of_nonneg_left (h i) (hs j).1.le

end Hopkins
