import CrankTransfer
import DirectMain
/-! Transport of the rank cycles by any intertwiner. -/
namespace OPAC.Crank.DirectTransfer
open Port Fibre
noncomputable section

variable {s : Bool} {n : Nat} {h : good s n} {r k : Bool}
local notation "p₀" => modN s
local notation "F" => Port.Direct.system s n h

def select (r : Bool) : Bij (Part n) (Part n) :=
  if r then ⟨Modified.exchange,Modified.exchange,Modified.twice,Modified.twice⟩
  else ⟨id,id,fun _ => rfl,fun _ => rfl⟩

variable (u : Intertwines h r k)
def transport := (select r).trans u.toBij

def residue (h : good s n) (k : Bool) (x : Part n) := ((K h k).wt x % p₀).toNat

theorem preserves (x : Part n) : residue h k ((transport u).f x)=(F).residue x := by
  unfold residue
  change ((K h k).wt (u.f ((select r).f x)) % p₀).toNat = rankMod p₀ x.val
  rw [u.residues]
  cases r with
  | false => rfl
  | true =>
    change Modified.modRank p₀ (Modified.exchange x)=_
    rw [Modified.transport h,Modified.twice]

theorem reflects (x : Part n) :
    (transport u).f (transpose x)=I (show 2≤n by have := enough h;omega) ((transport u).f x) := by
  cases r with
  | false => exact u.comm x
  | true =>
    change u.f (Modified.exchange (transpose x))=I _ (u.f (Modified.exchange x))
    rw [Modified.commutes,u.comm]

theorem backResidue (x : Part n) : residue h k x=(F).residue ((transport u).g x) := by
  rw [←preserves u,(transport u).right]

def cycles : Frame (Part n) (Port.Direct.Seed s n) p₀ where
  pos := positive s
  residue := residue h k
  bound x := by rw [backResidue u];exact (F).bound _
  atR i a := (transport u).f ((F).atR i a)
  back x := (F).back ((transport u).g x)
  index i b a := (preserves u _).trans ((F).index i b a)
  retract i b a := by rw [(transport u).left,(F).retract _ b]
  sectionLaw x := by rw [backResidue u,(F).sectionLaw,(transport u).right]

theorem conjugateTurn (x : Part n) :
    (cycles u).turn x=(transport u).f ((F).turn ((transport u).g x)) := by
  unfold Frame.turn
  change (transport u).f ((F).atR ((residue h k x+1)%p₀) _) = _
  rw [backResidue u];rfl

theorem actionLaws (x : Part n) :
    let f := cycles u
    (f.run x p₀=x ∧ ∀ i, 0<i → i<p₀ → f.run x i≠x) ∧
    (∀ i, residue h k (f.run x i)=(residue h k x+i)%p₀) ∧
    (f.turn (f.run x (p₀-1))=x ∧ f.run (f.turn x) (p₀-1)=x) ∧
    f.turn (I (by have := enough h;omega) (f.turn x))=I (by have := enough h;omega) x := by
  let f := cycles u
  refine ⟨f.exactPeriod x,f.rankLaw x,f.inverseLaw x,?_⟩
  apply f.reversed _ (Port.Direct.J s n).go _ x
  intro i b a
  change I _ ((transport u).f ((F).atR i a))=(transport u).f _
  rw [←reflects];exact congrArg (transport u).f (Port.Direct.reflectLaw h i b a)

#print axioms conjugateTurn
#print axioms actionLaws
end
end OPAC.Crank.DirectTransfer
