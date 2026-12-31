import Hopkins.TCMovingIntegral
import Hopkins.TCBoxDefs

/-! # Normalised complex density in one affine peak chart -/

noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

namespace MovingSignData

variable [Palette]
variable (h : MovingSignData x q L j u v m f a b z w d)

def rescaled (t s : ℝ) (p : Finset ℕ × Finset ℕ) (V : Fin 8 → ℝ)
    (i : ℕ) (y : Fin 8 → ℝ) : ℂ :=
  let r := (paperRank q L j (m i):ℝ)
  h.integrand i (tcLocalPoint t s p V r y) / (((∏ k, V k)*r^4*h.scale i : ℝ):ℂ)

def CellBound (t s ε : ℝ) (p : Finset ℕ × Finset ℕ) (V : Fin 8 → ℝ) : Prop :=
  ∃ B : (Fin 8 → ℝ) → ℝ, Integrable B ∧ ∀ᶠ i in atTop,
    ∀ y ∈ tcLocalBox ε V (paperRank q L j (m i)), ‖h.rescaled t s p V i y‖ ≤ B y

def CellLimit (t s : ℝ) (p : Finset ℕ × Finset ℕ) (V : Fin 8 → ℝ)
    (g : (Fin 8 → ℝ) → ℂ) : Prop :=
  ∀ y, Tendsto (fun i => h.rescaled t s p V i y) atTop (𝓝 (g y))

end MovingSignData
end Hopkins
