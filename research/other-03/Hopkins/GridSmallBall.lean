import Hopkins.FiniteTest
import Hopkins.FrequencyGrid
import Hopkins.FrequencyDecay

/-!
# A forty-dimensional small box estimate from discrete frequencies

For every pair of different tests, a sufficiently large finite set of
coefficients witnesses Fourier decay. The witnesses may depend on the
pair. The final constant is uniform in the increments and in the weights.
-/
namespace Hopkins
open Filter Topology MeasureTheory

def RichGrid (M : ℕ) (w : Fin 40 → ℕ → ℝ) (c d : ℝ) : Prop :=
  ∀ a b : Grid M, a ≠ b → ∃ s : Finset ℕ,
    c*(M:ℝ)^20 ≤ (s.card:ℝ) ∧ ∀ k ∈ s, d/(M:ℝ)^9 ≤ |gridWeight M w a b k|

theorem grid_box [Palette] {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ M : ℕ in atTop, ∀ (w : Fin 40 → ℕ → ℝ)
      (Δ : Fin 40 → (ℕ → ℝ) → ℝ), RichGrid M w c d → (∀ j, Measurable (Δ j)) →
      (∀ j, ∀ᵐ ω ∂model, Tendsto (fun n => ∑ k ∈ Finset.range n,
        w j k * (exponentialX ω k - 1)) atTop (𝓝 (Δ j ω))) →
      model.real {ω | ∀ j, |Δ j ω| ≤ 1/(M:ℝ)^12} ≤ K/(M:ℝ)^40 := by
  obtain ⟨K,hK,hdecay⟩ := frequency_decay hc (div_pos hd pal_real)
  refine ⟨4*(1+K),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hdecay] with M hM hM' w Δ hw hm ht
  letI : NeZero M := ⟨hM.ne'⟩
  have hpair (a b : Grid M) (hab : a ≠ b) :
      ‖∫ ω, phaseFactor (gridTest M Δ a ω - gridTest M Δ b ω) ∂model‖ ≤ K / (M:ℝ)^40 := by
    obtain ⟨s,hs,ha⟩ := hw a b hab
    refine (weighted_cf_decay s (gridWeight M w a b) (gridTest_diff ht a b)
      (by positivity : 0 ≤ d / (M:ℝ)^9) ha).trans ?_
    rw [div_right_comm]
    exact hM' s.card hs
  have hmass := finite_test (gridTest M Δ) (measurable_gridTest hm) (by positivity) hpair
  have hcard : (Fintype.card (Grid M) : ℝ) = (M:ℝ)^40 := by
    simp [Grid,Fintype.card_fun]
  have hsub : {ω | ∀ j, |Δ j ω| ≤ 1/(M:ℝ)^12} ⊆
      {ω | ∀ a : Grid M, |gridTest M Δ a ω| ≤ 1} := fun _ h => gridTest_small hM h
  refine (measureReal_mono hsub).trans (hmass.trans_eq ?_)
  rw [hcard, ← add_div, mul_div_assoc]

end Hopkins
