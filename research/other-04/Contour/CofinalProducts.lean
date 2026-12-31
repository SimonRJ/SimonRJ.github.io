import Contour.CofinalLayout
import Contour.ChargedProduct
import Contour.BlockGrowth

/-!
The fitted plan for an admissible multiplicity sequence, and the four
properties of a column used in the contour argument.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
variable [Setup]

namespace Growth
open Sweep Layout WindowLaw
variable {u n M : ℕ} {t : List ℕ}

structure Heights (M : ℕ) (t : List ℕ) where
  H : ℕ
  rest : List (ℕ × ℕ)
  shape : counts rest = t
  sorted : (expand rest).Pairwise (· ≥ ·)
  next : 1 < H
  later : ∀ i ∈ expand rest, 1 < i ∧ i < H
  high : col*(2*(H+2^firstIndex M)) ≤ M*M.sqrt

def plan (g : Recipe M t) (Y : Heights M t) : Plan M where
  k := firstIndex M
  b := second M
  H := Y.H
  rest := Y.rest
  odd := by unfold second nextOdd;omega
  sorted := Y.sorted
  next := Y.next
  later := Y.later
  high := Y.high
  upper := by rw [lengthOf,lengths,Y.shape,← sq];exact g.square

theorem fitted (S : Sampling (index u) n M) (g : Recipe M t) (Y : Heights M t) :
    ∃ x y, Built n (plan g Y) x y ∧
      (plan g Y).ks = 2^firstIndex M :: second M :: t ∧
      0 < rank ((plan g Y).row x y) ∧
      Cap (rank ((plan g Y).row x y)) M := by
  obtain ⟨x,y,h⟩ := build S (plan g Y)
  have c : (plan g Y).ks = 2^firstIndex M :: second M :: t := by simp [Plan.ks,plan,Y.shape]
  have r := h.len.symm
  rw [c,List.sum_cons,List.sum_cons,← Nat.add_assoc] at r
  refine ⟨x,y,h,c,?_,?_⟩
  · rw [r];positivity
  · rw [r];exact g.upper

end Growth

namespace Sweep
open Growth Singletons Layout WindowLaw Torus.Dominance Reduction

structure Regular (d M : ℕ) (f : ℕ → ℕ) : Prop where
  singleton : 1 ≤ f 1
  estimates : Estimates d f
  paid : Paid M f

variable {u n M : ℕ} {f : ℕ → ℕ}

end Sweep

end Contour.Tilt
