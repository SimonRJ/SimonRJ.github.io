import Hopkins.ExponentialCF

/-! Forty simultaneous increments evaluated at a finite frequency grid.
The normalization gives phases of absolute value at most one on the
small box. Differences of tests retain the exact scalar series law. -/
noncomputable section
namespace Hopkins
open MeasureTheory Filter Topology

abbrev Grid (M : ℕ) := Fin 40 → Fin M

def gridTest (M : ℕ) (Δ : Fin 40 → (ℕ → ℝ) → ℝ) (a : Grid M) (ω : ℕ → ℝ) :=
  ∑ j, ((M:ℝ)^11 / 40) * ((a j).val:ℝ) * Δ j ω

def gridWeight (M : ℕ) (w : Fin 40 → ℕ → ℝ) (a b : Grid M) (k : ℕ) : ℝ :=
  ∑ j, ((M:ℝ)^11 / 40) * (((a j).val:ℝ) - ((b j).val:ℝ)) * w j k

theorem gridTest_small {M : ℕ} (hM : 0 < M) {Δ : Fin 40 → (ℕ → ℝ) → ℝ} {ω : ℕ → ℝ}
    (h : ∀ j, |Δ j ω| ≤ 1/(M:ℝ)^12) (a : Grid M) : |gridTest M Δ a ω| ≤ 1 := by
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  unfold gridTest
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 40, (1/40:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : ((a j).val:ℝ) ≤ M := Nat.cast_le.mpr (a j).isLt.le
      rw [abs_mul,abs_of_nonneg (show 0 ≤ (M:ℝ)^11 / 40 * ((a j).val:ℝ) by positivity)]
      calc
        _ ≤ (M:ℝ)^11 / 40 * M * (1 / (M:ℝ)^12) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hj (by positivity)) (h j) (abs_nonneg _)
            (by positivity)
        _ = 1/40 := by field_simp; ring
    _ = 1 := by norm_num [Finset.sum_const]

theorem measurable_gridTest {M : ℕ} {Δ : Fin 40 → (ℕ → ℝ) → ℝ}
    (h : ∀ j, Measurable (Δ j)) (a : Grid M) : Measurable (gridTest M Δ a) :=
  Finset.measurable_sum _ fun j _ => (h j).const_mul _

theorem gridTest_diff [Palette] {M : ℕ} {w : Fin 40 → ℕ → ℝ} {Δ : Fin 40 → (ℕ → ℝ) → ℝ}
    (h : ∀ j, ∀ᵐ ω ∂model, Tendsto (fun n => ∑ k ∈ Finset.range n,
      w j k * (exponentialX ω k - 1)) atTop (𝓝 (Δ j ω))) (a b : Grid M) :
    ∀ᵐ ω ∂model, Tendsto (fun n => ∑ k ∈ Finset.range n,
      gridWeight M w a b k * (exponentialX ω k - 1)) atTop
      (𝓝 (gridTest M Δ a ω - gridTest M Δ b ω)) := by
  let c (j : Fin 40) := ((M:ℝ)^11 / 40) * (((a j).val:ℝ) - ((b j).val:ℝ))
  filter_upwards [ae_all_iff.mpr h] with ω hω
  have he : gridTest M Δ a ω - gridTest M Δ b ω = ∑ j, c j * Δ j ω := by
    rw [gridTest,gridTest,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c,mul_sub,sub_mul]
  rw [he]
  have ht := tendsto_finset_sum (Finset.univ : Finset (Fin 40))
    (fun j _ => (hω j).const_mul (c j))
  apply ht.congr'
  filter_upwards with n
  simp only [c,gridWeight,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

end Hopkins
