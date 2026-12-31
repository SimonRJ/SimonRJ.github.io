import Safety
namespace OPAC.Engine
def allAt (h w : Nat) (b : Block) :=
  if atWeight h b w ≠ w then 0 else b.count
def zero (h : Nat) (b : Block) := capacity h ⟨0,false⟩ b

structure Certified (a : List Nat) (n h : Nat) : Prop where
  ok : ∀ b∈(deck a n h).1, proper b
  symm : ((deck a n h).1.map mirror).Perm (deck a n h).1
  fixed : ((deck a n h).1.map (zero h)).sum=get a 0
  amounts : ∀ w : Nat, (((deck a n h).1.map (allAt h w)).sum:Int)=mass a w
end OPAC.Engine
