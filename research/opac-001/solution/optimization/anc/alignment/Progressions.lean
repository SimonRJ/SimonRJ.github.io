import Feasible
import RankConclusion
import CrankSharp
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port OPAC.Crank.Tail
noncomputable section
open Classical
variable {n k h : Nat}
theorem actualCrank (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6))
    (d : 130≤n → Decreasing v) :
    Coefficients (Crank.ordinary v) h (crankE k) := by
  have r : row (period h) 1 n := by unfold row period;omega
  have a : period h/2=h := by unfold period;omega
  have u : uniformStep (Crank.Tail.family v (period h) 1) (Fibre.width (period h/2) 1) 1 := by
    by_cases y : h=5
    · subst h;exact modifiedEleven v (by omega) Crank.Op.support11
    · exact fiveSeven v r (by unfold period;omega)
  obtain ⟨f,w,t,y,z⟩ := Crank.Tail.complete v r d u
  have endpt := modifiedEnd v (period h) r (by unfold period;omega)
  rw [a] at w endpt
  refine crankCoefficients v pos prog _ f w t (Int.le_of_eq endpt.symm) ?_ ?_
  · intro j
    have b := (y (by unfold deficit;omega)).2
    exact Int.le_of_eq b.symm
  · split
    · have := (y (by unfold deficit;omega)).1
      omega
    · exact Int.le_trans (z (by unfold deficit;omega)) (by omega)
end
end OPAC.Variation.Perm
namespace OPAC.Engine
open OPAC.Variation.Perm
variable {n h k : Nat}

def Result (r f : Bool) (h : Nat) (x : Shape) : Prop :=
  ∃ y : Shape, (execute r f h x).1=some y ∧ IsPart y ∧ y.sum=x.sum ∧
      (execute r f h x).2≤total x.sum ∧
      statistic r y%period h=(statistic r x+deltaStep f)%period h

theorem rankRuntime (x : Shape) (v : IsPart x) (f : Bool)
    (prog : (h=2 ∧ x.sum=5*k+4) ∨ (h=3 ∧ x.sum=7*k+5)) :
    Result true f h x := by
  have b : 2≤x.sum := by omega
  have c := rankCoefficients prog (Tail.rankMonotone x.sum)
  obtain ⟨B,l,e,g⟩ := available (r:=true) b c
  exact runtime true f h (by omega) x v b B l e g

theorem crankRuntime (x : Shape) (v : IsPart x) (f : Bool) (pos : 1≤k)
    (prog : (h=2 ∧ x.sum=5*k+4) ∨ (h=3 ∧ x.sum=7*k+5) ∨ (h=5 ∧ x.sum=11*k+6)) :
    Result false f h x := by
  have b : 2≤x.sum := by omega
  have c := actualCrank b pos prog (Crank.Tail.decreasing b)
  obtain ⟨B,l,e,g⟩ := available (r:=false) b c
  exact runtime false f h (by omega) x v b B l e g
#print axioms rankRuntime
#print axioms crankRuntime
end OPAC.Engine
