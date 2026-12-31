import CrankUnconditional
import VariationBase
/-! The complete ordinary crank optima, including the interior steps
of a single action, with no assumptions on crank counts. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre
variable {n k h : Nat}

theorem crankSharp (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) :
    (∀ {F}, (l : Laws (Crank.ordinary v) h F) → Lower l (crankE k)) ∧
    (∀ a : Nat, 2≤a → a≤period h-2 → OtherLower (Crank.ordinary v) h a) ∧
    Simultaneous (Crank.ordinary v) h (crankE k) :=
  ⟨(crankNecessary v pos prog).1,(crankNecessary v pos prog).2,
    crankAttainment v pos prog (Crank.Tail.decreasing v)⟩

theorem crankPowers (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) :
    ∃ (F : Bij (Port.Part n) (Port.Part n)) (l : Laws (Crank.ordinary v) h F),
      Attains l (crankE k) ∧ (∀ x t, Fibre.run F.f x t=x ↔ t%period h=0) ∧
      ∀ a : Nat, 2≤a → a≤period h-2 →
        OtherSharp (Crank.ordinary v) h a (power F a) ∧
        (∀ x t, Fibre.run (power F a).f x t=x ↔ t%period h=0) := by
  obtain ⟨F,l,e,g⟩ := (crankSharp v pos prog).2.2
  exact ⟨F,l,e,firstPeriod l,fun a s t =>
    ⟨g a s t,otherPeriod (by omega) s t (g a s t).1⟩⟩

theorem kZero (prog : (h=2 ∧ n=4) ∨ (h=3 ∧ n=5) ∨ (h=5 ∧ n=6)) (v : 2≤n) :
    ExactTable (Crank.ordinary v) h (if h=2 then 8 else if h=3 then 10 else 12)
      (if h=2 then 6 else if h=3 then 8 else 12) (if h=2 then 24 else if h=3 then 36 else 40) := by
  obtain ⟨a,b,c⟩ := smallCrankExact
  rcases prog with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  · exact b
  · exact c

theorem deficitRepair {p b : Nat} (v : 2≤n) (r : Crank.Tail.listed p b 1 n) :
    Repair (Crank.Tail.family v p b) (p/2) b := by
  obtain ⟨a,c,d,e⟩ := fourRepairs
  rcases r with ⟨rfl,rfl|rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact a
  · exact e
  · exact c
  · exact d

#print axioms crankSharp
#print axioms crankPowers
#print axioms kZero
#print axioms deficitRepair
end OPAC.Variation.Perm
