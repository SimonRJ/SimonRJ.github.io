import CrankEleven
/-! The interval criterion on the actual crank weights. The two explicit
hypotheses are invoked only above the finite verification range. -/
namespace OPAC.Crank.Tail
open Fibre
noncomputable section
variable {n p b : Nat}

theorem sameStep (v : 2≤n) (p : Nat) (u : uniformStep (ordinary v) p 1) :
    uniformStep (adjusted v p) p 1 := by
  have g (i : Int) :
      num (adjusted v p).toEnum (fun x => (adjusted v p).wt x%p=i%p) =
      num (ordinary v).toEnum (fun x => (ordinary v).wt x%p=i%p) := by
    apply byTerms
    intro x _
    exact congrArg ind (congrArg (fun z : Int => z=i%p) (unchanged p x v))
  intro i
  exact (g i).trans ((u i).trans (g (i+1)).symm)

theorem allUniform (v : 2≤n) (r : row p b n)
    (u : 130≤n → p=11 → uniformStep (ordinary v) 11 1) :
    uniformStep (family v p b) (Fibre.width (p/2) b) b := by
  by_cases l : n<130
  · exact finiteSmall v r l
  by_cases e : p=11
  · subst p
    have a : b=1 := by unfold row at r;omega
    rw [a];exact sameStep v 11 (u (by omega) rfl)
  · exact fiveSeven v r e

theorem familyFixed (v : 2≤n) (p b : Nat) : (family v p b).s=OPAC.Tail.s n := by
  unfold family;split
  · exact adjustedFixed v p
  · exact fixedCount v

theorem intervals (v : 2≤n) (r : row p b n) (d : 130≤n → Decreasing v)
    (u : 130≤n → p=11 → uniformStep (ordinary v) 11 1) :
    (∃ f, Laws (family v p b) (p/2) b f) ↔ ¬deficit n := by
  obtain ⟨f,e,pos,bad,good⟩ := complete v r d (allUniform v r u)
  rw [actionCriterion _ _ _ (by have := rowMin r;omega) f e,familyFixed,and_iff_right pos]
  exact ⟨fun w g => by have := bad g;omega,good⟩

theorem finiteIntervals (v : 2≤n) (r : row p b n) (l : n<130) :
    (∃ f, Laws (family v p b) (p/2) b f) ↔ ¬deficit n :=
  intervals v r (by intro;omega) (by intro;omega)

def listed (p b k n : Nat) :=
    (p=5 ∧ (b=1 ∨ b=2) ∧ n=5*k+4) ∨
    (p=7 ∧ b=1 ∧ n=7*k+5) ∨ (p=11 ∧ b=1 ∧ n=11*k+6)

theorem listedIff {k : Nat} (v : 2≤n) (r : listed p b k n) (d : 130≤n → Decreasing v)
    (u : 130≤n → p=11 → uniformStep (ordinary v) 11 1) :
    (∃ f, Laws (family v p b) (p/2) b f) ↔ k≠1 := by
  unfold listed at r
  rw [intervals v (by unfold row;omega) d u]
  unfold deficit;omega

theorem finiteListed {k : Nat} (v : 2≤n) (r : listed p b k n) (l : n<130) :
    (∃ f, Laws (family v p b) (p/2) b f) ↔ k≠1 :=
  listedIff v r (by intro;omega) (by intro;omega)

#print axioms intervals
#print axioms finiteIntervals
#print axioms listedIff
#print axioms finiteListed
end
end OPAC.Crank.Tail
