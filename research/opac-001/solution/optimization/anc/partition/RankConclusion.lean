import RankSynthesis
import DurfeeDrop
import VariationDecrease
import VariationBase
import TailComplete

/-! Removing the multiplicity hypothesis in Sections 9 and 10.
All inputs are verified on the ordinary partition inventory. -/

namespace OPAC.Tail
open OPAC.Durfee

theorem rankMonotone (N : Nat) (h : 39≤N) : RankDecreasing N :=
  rankDecreasing (Start.synthesis PF.T5) smallDrop N h

#print axioms rankMonotone

theorem centralBound (N p : Nat) (ok : admissible N p) :
    if N≤2*p+p/2+2 then centred N p 0=s N else (s N:Int)+2≤centred N p 0 :=
  centralEstimate N p ok (rankMonotone N)
#print axioms centralBound

theorem exactSix (N p : Nat) (ok : admissible N p) :
    centred N p 0=s N ↔
      (p=5 ∧ (N=4 ∨ N=9 ∨ N=14)) ∨ (p=7 ∧ (N=5 ∨ N=12 ∨ N=19)) :=
  equalityCases N p ok (rankMonotone N)
#print axioms exactSix

theorem interiorBound (N p : Nat) (ok : admissible N p) (x : Int) (l : 2-(N:Int)+p≤x)
    (u : x≤(N:Int)-1-2*p) (r : x%p=((N:Int)-1)%p) :
    2 ≤ C N p x :=
  interiorAll N p ok (rankMonotone N) x l u r
#print axioms interiorBound

theorem quotientBound (N p : Nat) (ok : admissible N p) :
    (∀ i, 0≤centred N p i) ∧ (s N:Int)≤centred N p 0 :=
  coefficients N p ok (rankMonotone N)
#print axioms quotientBound

theorem modifiedIntervals (N p : Nat) (ok : admissible N p) :
    Fibre.Intervals (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 :=
  intervalsAll N p ok (rankMonotone N)
#print axioms modifiedIntervals

theorem modifiedAction (N p : Nat) (ok : admissible N p) :
    ∃ u, Fibre.Laws (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 u :=
  actionAll N p ok (rankMonotone N)
#print axioms modifiedAction

end OPAC.Tail

namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
variable {h n k : Nat}

theorem rankSharp (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    (∀ {F}, (l : Laws (Crank.rankWorld n) h F) → Lower l (rankE (modulus h) n)) ∧
    (∀ a : Nat, 2≤a → a≤period h-2 → OtherLower (Crank.rankWorld n) h a) ∧
    Simultaneous (Crank.rankWorld n) h (rankE (modulus h) n) :=
  ⟨(rankMinima prog).1,(rankMinima prog).2.1,(rankMinima prog).2.2 (Tail.rankMonotone n)⟩

theorem singleSharp (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    (∃ (F : Bij (Part n) (Part n)) (l : Laws (Crank.rankWorld n) h F), Exceptions l=1) ∧
    (∀ {F : Bij (Part n) (Part n)} (l : Laws (Crank.rankWorld n) h F),
      1≤Exceptions l ∧ (Exceptions l=1 →
        ∀ b, Spread (Crank.rankWorld n) F b ↔ 2*(n:Int)-2≤b)) :=
  ⟨oneExists prog (Tail.rankMonotone n), oneNecessary prog⟩

theorem rankPowers (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    ∃ (F : Bij (Part n) (Part n)) (l : Laws (Crank.rankWorld n) h F),
      Attains l (rankE (modulus h) n) ∧ (∀ x t, Fibre.run F.f x t=x ↔ t%period h=0) ∧
      ∀ a : Nat, 2≤a → a≤period h-2 →
        OtherSharp (Crank.rankWorld n) h a (power F a) ∧
        (∀ x t, Fibre.run (power F a).f x t=x ↔ t%period h=0) := by
  obtain ⟨F,l,e,g⟩ := (rankSharp prog).2.2
  exact ⟨F,l,e,firstPeriod l,fun a s t =>
    ⟨g a s t,otherPeriod (by omega) s t (g a s t).1⟩⟩

#print axioms rankSharp
#print axioms singleSharp
#print axioms rankPowers
end OPAC.Variation.Perm
