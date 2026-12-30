import Hopkins.SaddleSign

/-! Explicit saddle and sign conclusions before comparison with the integral. -/
noncomputable section
namespace Hopkins
open Filter Topology

def movingPhase (q L j : ℕ) (m : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) :=
  columnPhase (f i) (paperRank q L j (m i) : ℝ)

def movingFirst (q L j : ℕ) (m : ℕ → ℕ) (i : ℕ) :=
  ((ratioLayout paperScale paperCore q L j (m i)).first : ℝ) / paperRank q L j (m i)

def movingSecond (q L j : ℕ) (m : ℕ → ℕ) (i : ℕ) :=
  ((ratioLayout paperScale paperCore q L j (m i)).second : ℝ) / paperRank q L j (m i)

structure MovingSignData (x : ℕ → ℝ) (q L j : ℕ) (u v : ℝ)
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
  negative : d < 0
  value : limitingMultiplier x q L j a b = (d:ℂ)
  limit : Tendsto (fun i => columnMultiplier (f i) q L j (m i) (z i) (w i)) atTop (𝓝 (d:ℂ))
  eventual : ∀ᶠ i in atTop, (columnMultiplier (f i) q L j (m i) (z i) (w i)).im = 0 ∧
    (columnMultiplier (f i) q L j (m i) (z i) (w i)).re < 0

end Hopkins
