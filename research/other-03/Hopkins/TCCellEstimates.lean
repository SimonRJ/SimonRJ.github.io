import Hopkins.TCCellDefs
import Hopkins.TCLocal
import Hopkins.TCBox

/-!
# Reduction to one balanced assignment and pointwise controls

The labelled assignments need no uniformity in their constants, since
their set is finite. Their normalized complex limits add with exactly
forty copies of the value for a single balanced configuration.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set MeasureTheory OPAC038 OPAC038.Singletons

def CellEstimates [Palette] : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ x : ℕ → ℝ, ∀ u v : ℝ,
    ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
      (∀ i, f i ∈ columns (m i)) → ProfileLimit (stretch Limit.alpha) x m f →
      ∀ (a b : ℂ) (z w : ℕ → ℂ) (d : ℝ) (h : MovingSignData x q L j u v m f a b z w d),
      ∀ t s ρ R D δ : ℝ, t ∈ Ioo (0:ℝ) 1 → s ∈ Ioo (0:ℝ) 1 → t ≠ 1-t → s ≠ 1-s →
        h.left.curve t = a → h.right.curve s = b →
        0 < ρ → ρ < 1 → 0 < R → 0 < D → 0 < δ → h.RegularContours t s ρ R D δ →
        ∃ (ε : ℝ) (V : Fin 8 → ℝ) (p₀ : Finset ℕ × Finset ℕ) (g : (Fin 8 → ℝ) → ℂ),
          TCSeparated t s ε ∧ (∀ k, 0 < V k) ∧ p₀ ∈ twoSixAssignments ∧ twoSixBalanced p₀ ∧
          h.CellLimit t s p₀ V g ∧ (∫ y, g y) = (d:ℂ)/40 ∧
          ∀ p ∈ twoSixAssignments, h.CellBound t s ε p V ∧
            (¬twoSixBalanced p → h.CellLimit t s p V 0) ∧
            (twoSixBalanced p → ∀ᶠ i in atTop,
              (∫ y in tcCell t s ε p, h.integrand i y ∂cubeMeasure 7) =
                ∫ y in tcCell t s ε p₀, h.integrand i y ∂cubeMeasure 7)

theorem tc_cell_sum {F : ℕ → (Fin 8 → ℝ) → ℂ} {t s ε d : ℝ} {S : ℕ → ℝ}
    (he : TCSeparated t s ε) (hi : ∀ᶠ i in atTop, Integrable (F i) (cubeMeasure 7))
    (hmain : ∀ p ∈ twoSixAssignments, twoSixBalanced p →
      Tendsto (fun i => (∫ y in tcCell t s ε p, F i y ∂cubeMeasure 7)/(S i:ℂ))
        atTop (𝓝 ((d:ℂ)/40)))
    (hrest : ∀ p ∈ twoSixAssignments, ¬twoSixBalanced p →
      Tendsto (fun i => (∫ y in tcCell t s ε p, F i y ∂cubeMeasure 7)/(S i:ℂ))
        atTop (𝓝 0)) :
    Tendsto (fun i => (∫ y in tcBox t s ε, F i y ∂cubeMeasure 7)/(S i:ℂ))
      atTop (𝓝 (d:ℂ)) := by
  let T (p : Finset ℕ × Finset ℕ) (i : ℕ) :=
    (∫ y in tcCell t s ε p, F i y ∂cubeMeasure 7)/(S i:ℂ)
  have hp (p) (hp : p ∈ twoSixAssignments) :
      Tendsto (T p) atTop (𝓝 (if twoSixPower p = 10 then (d:ℂ)/40 else 0)) := by
    by_cases h : twoSixPower p = 10
    · rw [if_pos h]
      exact hmain p hp ((two_six_power hp).2.mp h)
    · rw [if_neg h]
      exact hrest p hp (mt (two_six_power hp).2.mpr h)
  have ht := tendsto_finset_sum twoSixAssignments hp
  rw [← Finset.sum_filter, Finset.sum_const, two_six_count, nsmul_eq_mul, Nat.cast_ofNat,
    show (40:ℂ) * ((d:ℂ)/40) = d by ring] at ht
  apply ht.congr'
  filter_upwards [hi] with i h
  rw [tc_box_split he h, Finset.sum_div]

theorem tc_cell_sum_norm {F : ℕ → (Fin 8 → ℝ) → ℂ} {t s ε : ℝ} {S : ℕ → ℝ}
    (he : TCSeparated t s ε) (hi : ∀ᶠ i in atTop, Integrable (F i) (cubeMeasure 7))
    (hb : ∀ p ∈ twoSixAssignments, ∃ B : ℝ, ∀ᶠ i in atTop,
      (∫ y in tcCell t s ε p, ‖F i y‖ ∂cubeMeasure 7)/(S i) ≤ B) :
    ∃ B : ℝ, ∀ᶠ i in atTop, (∫ y in tcBox t s ε, ‖F i y‖ ∂cubeMeasure 7)/(S i) ≤ B := by
  choose! B hB using hb
  refine ⟨∑ p ∈ twoSixAssignments, B p,?_⟩
  filter_upwards [hi,(Finset.eventually_all twoSixAssignments).mpr hB] with i hi' hB'
  rw [tc_box_split he hi'.norm,Finset.sum_div]
  exact Finset.sum_le_sum hB'

end Hopkins
