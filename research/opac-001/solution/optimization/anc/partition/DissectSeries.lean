import DissectCone
namespace OPAC.Dissect
noncomputable section
open Classical

abbrev Series := Int → Int
def regular (f : Series) := ∀ n : Int, n<0 → f n = 0
def conv (f g : Series) (N : Int) :=
  total (List.range (N.toNat+1)) (fun i => f i * g (N-i))
def unitS (N : Int) : Int := if N=0 then 1 else 0
def shiftS (d : Int) (f : Series) : Series := fun N => f (N-d)
def plusS (f g : Series) : Series := fun N => f N+g N
def timesS (a : Int) (f : Series) : Series := fun N => a*f N

variable {X Y : Type}
def gen (P : X → Prop) (w s : X → Int) (N : Int) :=
  evalZ (fun x => if P x then atN N (w x) (s x) else 0)
def properS (P : X → Prop) (w : X → Int) :=
  (∀ x, P x → 0≤w x) ∧ (∀ N : Int, Small (fun x => P x ∧ w x ≤ N))

def pentSeries (p : Int) :=
  gen (fun _ : Int => True) (fun a => p*p*pent a) sigma
def jWeight (p r a : Int) := p*p*Lattice.T a + 2*p*r*a
