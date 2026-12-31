import CrankIntervals
import DissectWin
namespace OPAC.Crank.Tail
open Fibre
variable {n p b : Nat}

theorem uniformEleven (v : 2≤n) (h : n%11=6) : uniformStep (ordinary v) 11 1 := by
  intro i
  exact (ordinaryUniform11 n h i).trans (ordinaryUniform11 n h (i+1)).symm

theorem everyRow (v : 2≤n) (r : row p b n) :
    uniformStep (family v p b) (Fibre.width (p/2) b) b := by
  apply allUniform v r
  intro _ e
  exact uniformEleven v (by unfold row at r;omega)

theorem anySize {k : Nat} (v : 2≤n) (r : listed p b k n) (d : 130≤n → Decreasing v) :
    (∃ f, Laws (family v p b) (p/2) b f) ↔ k≠1 :=
  listedIff v r d (fun _ _ => uniformEleven v (by unfold listed at r;omega))
#print axioms anySize
end OPAC.Crank.Tail
