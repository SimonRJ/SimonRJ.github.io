import Contour.TailClosure
import Contour.ShiftLength
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Independent centred phase statistics in the compact model

Each block has its own probability space. The weighted second moment
includes the exponential of the absolute scaled phase on that block.
The full sum is taken under the product measure. No independence of
blocks in the original contour density is asserted.
-/

noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset
namespace Contour.Compact
open OPAC038 OPAC038.Compact
open Tilt Tilt.Sweep Tilt.Growth

/-- The input needed from one block, including integrability. -/
structure Centered {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (W : E → ℝ) (b : ℝ) : Prop where
  wi : Integrable W μ
  mean : (∫ x, W x ∂μ) = 0
  ri : Integrable (fun x => W x ^ 2 * exp |W x|) μ
  moment : (∫ x, W x ^ 2 * exp |W x| ∂μ) ≤ b

section Single
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {W : E → ℝ} {b : ℝ}

theorem Centered.neg (h : Centered μ W b) : Centered μ (fun x => -W x) b := by
  refine ⟨h.wi.neg,?_,?_,?_⟩
  · rw [integral_neg,h.mean,neg_zero]
  · simpa only [neg_sq,abs_neg] using h.ri
  · simpa only [neg_sq,abs_neg] using h.moment

end Single

section Independent
variable {n : ℕ} {E : Fin n → Type*} [∀ i, MeasurableSpace (E i)]
    (μ : (i : Fin n) → Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (W : (i : Fin n) → E i → ℝ) {K v : ℝ}

end Independent

end Contour.Compact

