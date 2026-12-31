import Hopkins.SaddleSign

/-! Explicit saddle and sign conclusions before comparison with the integral. -/
noncomputable section
namespace Hopkins
open Filter Topology

def movingPhase [Palette] (q L j : ℕ) (m : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) :=
  columnPhase (f i) (paperRank q L j (m i) : ℝ)

def movingFirst [Palette] (q L j : ℕ) (m : ℕ → ℕ) (i : ℕ) :=
  ((ratioLayout paperScale paperCore q L j (m i)).first : ℝ) / paperRank q L j (m i)

def movingSecond [Palette] (q L j : ℕ) (m : ℕ → ℕ) (i : ℕ) :=
  ((ratioLayout paperScale paperCore q L j (m i)).second : ℝ) / paperRank q L j (m i)

structure MovingSignData [Palette] (x : ℕ → ℝ) (q L j : ℕ) (u v : ℝ)
    (m : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (a b : ℂ) (z w : ℕ → ℂ) (d : ℝ) : Prop where
  left : PeakWitness (limitPhase x (1 - 1/(j:ℝ))) (q + 1/(j:ℝ)) u a
  right : PeakWitness (limitPhase x (1 - 1/(j:ℝ))) q v b
  ne : a ≠ b
  leftLim : Tendsto z atTop (𝓝 a)
  rightLim : Tendsto w atTop (𝓝 b)
  leftPeak : ∀ᶠ i in atTop, PeakWitness (movingPhase q L j m f i) (movingFirst q L j m i)
    ((z i).re / ‖z i‖) (z i)
  rightPeak : ∀ᶠ i in atTop, PeakWitness (movingPhase q L j m f i) (movingSecond q L j m i)
    ((w i).re / ‖w i‖) (w i)
  sign : 0 < d * (chebU u (L-1) * chebCube v (L-3))
  value : limitingMultiplier x q L j a b = (d:ℂ)
  limit : Tendsto (fun i => columnMultiplier (f i) q L j (m i) (z i) (w i)) atTop (𝓝 (d:ℂ))
  eventual : ∀ᶠ i in atTop, (columnMultiplier (f i) q L j (m i) (z i) (w i)).im = 0 ∧
    0 < d * (columnMultiplier (f i) q L j (m i) (z i) (w i)).re

theorem MovingSignData.ne_zero [Palette] {x : ℕ → ℝ} {q L j : ℕ} {u v : ℝ}
    {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}
    (h : MovingSignData x q L j u v m f a b z w d) : d ≠ 0 := by
  rintro rfl
  simpa using h.sign

end Hopkins
