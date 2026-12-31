import DissectCone
namespace OPAC.Dissect
noncomputable section
open Classical

abbrev Series := Int → Int
def conv (f g : Series) (N : Int) :=
  total (List.range (N.toNat+1)) (fun i => f i * g (N-i))

variable {X Y : Type}
def gen (P : X → Prop) (w s : X → Int) (N : Int) :=
  evalZ (fun x => if P x then atN N (w x) (s x) else 0)
def properS (P : X → Prop) (w : X → Int) :=
  (∀ x, P x → 0≤w x) ∧ (∀ N : Int, Small (fun x => P x ∧ w x ≤ N))

def jWeight (p r a : Int) := p*p*Lattice.T a + 2*p*r*a
