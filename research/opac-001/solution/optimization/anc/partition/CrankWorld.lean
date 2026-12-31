import CrankFixed
import TailWorld
import Recover
/-! Integer weights and reflections on all partitions, sharing the same
enumeration. The number of fixed points is that of self-conjugates. -/
namespace OPAC.Crank
open Port Fibre
variable {n : Nat}

def rankWorld (n : Nat) : World (Part n) where
  toEnum := Tail.partEnum n
  wt x := rank x.val
  rev := transpose
  inv := Modified.twiceJ
  flip x := (conjugation _ x.property.1).2.1

def ordinary (h : 2≤n) : World (Part n) where
  toEnum := Tail.partEnum n
  wt x := crank x.val
  rev := I h
  inv := twice h
  flip := negates h

def adjusted (h : 2≤n) (p : Nat) : World (Part n) where
  toEnum := Tail.partEnum n
  wt := modified p
  rev := I h
  inv := twice h
  flip := modifiedNegates h p

theorem rankHist (n m : Nat) : (rankWorld n).n m=Tail.ordinary n m := by
  rw [Tail.ordinary,Tail.rankRows,Tail.enumCount]
  simp only [decide_eq_true_eq];rfl

theorem rankFixed (n : Nat) : (rankWorld n).s=Tail.s n := by
  rw [Tail.s,Tail.self,Tail.enumCount]
  simp only [decide_eq_true_eq]
  apply byTerms
  intro x _
  have g : (rankWorld n).rev x=x ↔ conjugate x.val=x.val :=
    ⟨fun t => congrArg Subtype.val t,fun t => Subtype.ext t⟩
  exact congrArg ind (propext g)

theorem equalSize {X Y : Type} (a : Enum X) (b : Enum Y) (u : Bij X Y) :
    a.all.length=b.all.length := by
  have t := (same (image a u) b).length_eq
  simpa [image] using t

theorem fixedCount (h : 2≤n) : (ordinary h).s=Tail.s n := by
  rw [←rankFixed,World.s,World.s,←restrictSize,←restrictSize]
  exact congrArg Int.ofNat (equalSize _ _ (fixedBijection h))

theorem adjustedFixed (h : 2≤n) (p : Nat) : (adjusted h p).s=Tail.s n := fixedCount h

theorem histogram (h : 2≤n) (m : Int) :
    (ordinary h).n m=(((parts n).filter fun x => decide (crank x=m)).length:Int) := by
  rw [Tail.enumCount]
  simp only [decide_eq_true_eq];rfl

#print axioms rankFixed
#print axioms fixedCount
#print axioms adjustedFixed
end OPAC.Crank
