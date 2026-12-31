import CrankBatch
import CrankMonotone
import CoreStepTwo
/-! Central coefficients and nonnegativity for the crank quotients. -/
namespace OPAC.Crank.Tail
open Fibre
noncomputable section
variable {n p b : Nat}

theorem central (v : 2≤n) (r : row p b n) (d : 130≤n → Decreasing v) :
    let z := quotient v p b 0-(OPAC.Tail.s n:Int)
    if deficit n then z= -2 ∧ quotient v p b b=1 else if tied p b n then z=0 else 0<z := by
  by_cases l : n<130
  · exact centralSmall v r l
  have g : 130≤n := by omega
  have e : ¬deficit n := by unfold deficit;omega
  have f : ¬tied p b n := by unfold tied;omega
  dsimp only
  rw [ite_eq_right e,ite_eq_right f]
  exact Int.sub_pos_of_lt (centreLarge v r g (d g))

theorem positiveAll (v : 2≤n) (r : row p b n) (d : 130≤n → Decreasing v)
    (f : finite (quotient v p b)) (i : Int) : 0≤quotient v p b i := by
  have t : 0<(b:Int) := by have := rowMin r;omega
  by_cases z : n<44
  · have g := positiveLow v r z i.natAbs
    by_cases a : 0≤i
    · rwa [Int.natAbs_of_nonneg a] at g
    have e := centerSymm _ _ _ t f (expansion (family v p b) (p/2) _ t) i
    change quotient v p b (-i)=quotient v p b i at e
    rwa [show (i.natAbs:Int)= -i by omega,e] at g
  have u : 44≤n := by omega
  have j : Decreasing v := by
    by_cases l : n<130
    · exact decreasingSmall v u l
    exact d (by omega)
  exact nonneg _ t (stepDecreasing v r u j) _ (rowStart r) f i

theorem complete (v : 2≤n) (r : row p b n) (d : 130≤n → Decreasing v)
    (u : uniformStep (family v p b) (Fibre.width (p/2) b) b) :
    finite (quotient v p b) ∧
    (family v p b).n=Fibre.expand (p/2) b (quotient v p b) ∧
    (∀ i, 0≤quotient v p b i) ∧
    (deficit n → quotient v p b 0=(OPAC.Tail.s n:Int)-2 ∧ quotient v p b b=1) ∧
    (¬deficit n → (OPAC.Tail.s n:Int)≤quotient v p b 0) := by
  have t : 0<(b:Int) := by have := rowMin r;omega
  have g := finiteCoeff _ _ _ t u
  have e := central v r d
  dsimp only at e
  refine ⟨g,expansion _ _ _ t,positiveAll v r d g,?_,?_⟩
  · intro h;rw [ite_eq_left h] at e;exact ⟨by omega,e.2⟩
  · intro h;rw [ite_eq_right h] at e;split at e <;> omega

theorem fiveSeven (v : 2≤n) (r : row p b n) (l : p≠11) :
    uniformStep (family v p b) (Fibre.width (p/2) b) b := by
  rcases r with ⟨rfl,rfl|rfl,q⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,q⟩
  · exact standardUniform v 5 (.inl ⟨rfl,q⟩)
  · exact shiftTwo v q
  · exact standardUniform v 7 (.inr ⟨rfl,q⟩)
  · contradiction

#print axioms complete
#print axioms central
#print axioms fiveSeven
end
end OPAC.Crank.Tail
