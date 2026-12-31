import Contour.AllRatios

/-!
# The number of colours

For ordinary partitions there is one colour. For the wreath product of a finite
group with a symmetric group there is one colour for every conjugacy class of the
finite group. All definitions that depend on this number take it from the class
below, so that the same proofs serve both cases. The class also records which columns
are left out of the contour estimates, with the estimates that hold for all others.
-/
namespace Hopkins

class Palette where
  count : ℕ
  pos : 0 < count
  bad : ℕ → (ℕ → ℕ) → Bool
  supply : Contour.AllRatios.Supply count (fun n f => bad n f = false)

/-- One colour: ordinary partitions. -/
noncomputable def Palette.one : Palette :=
  ⟨1,one_pos,OPAC038.Tilt.ExactDegree.excluded,Contour.AllRatios.supply_one⟩

/-- The number of colours. -/
def pal [Palette] : ℕ := Palette.count

theorem pal_pos [Palette] : 0 < pal := Palette.pos
theorem pal_real [Palette] : (0:ℝ) < pal := by exact_mod_cast pal_pos
theorem pal_one [Palette] : (1:ℝ) ≤ pal := by exact_mod_cast pal_pos

/-- The typical size of the multiplicities in degree `n`. -/
noncomputable def stretch [Palette] (α : ℝ) (n : ℕ) : ℝ := √((pal*n:ℕ):ℝ)/α

/-- The size of the fluctuation, smaller when there are more colours. -/
noncomputable def edgeStep [Palette] : ℝ := 1/(2048*pal)

theorem edgeStep_pos [Palette] : 0 < edgeStep := by
  have := pal_real
  unfold edgeStep; positivity

theorem edgeStep_le [Palette] : edgeStep ≤ 1/2048 := by
  unfold edgeStep
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [pal_one])

end Hopkins
