import GridBits
import Ferrers
import SmallOrbit
import GridMain
import ShapeInversion
import GridCases
import GridCost
import GridUnique

namespace OPAC.Grid
-- A statement without the equal-totals hypothesis for the actual successor.
theorem notSorted {p n : Nat} (h : Prog p n) (l : 9≤n) :
    ∃ x y : Shape, validInput p n 0 x ∧ validInput p n 0 y ∧ x<y ∧
      forward p n y<forward p n x :=
  inversionBeyondFirst (by unfold Prog at h;omega) (totals h) l
theorem forced {p n : Nat} (h : Prog p n) (r t : Int) (F : Word → Word) :
    (∃ Q, Rounded (2*n+1) (cap p n r) (cap p n t) Q ∧ realizes (2*n+1) (cap p n r) F Q) ↔
      ∀ u : Word, u.length=2*n+1 → cap p n r u=1 →
        F u=send (cap p n r) (cap p n t) (2*n+1) u :=
  characterization (tree _ _ _) (tree _ _ _) (totals h r t) F
#print axioms notSorted
#print axioms forced
end OPAC.Grid
