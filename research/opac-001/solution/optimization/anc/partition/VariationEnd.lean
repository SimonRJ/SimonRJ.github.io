import VariationPeriod
import CrankFinal
import CrankUniform11
import DissectWin

/-! Specialization to all three ordinary crank progressions. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port OPAC.Crank.Tail
noncomputable section
open Classical
variable {n k h : Nat}

theorem modifiedEnd (v : 2≤n) (p : Nat) (r : row p 1 n) (u : p<n) :
    quotient v p 1 ((n:Int)-↑(p/2:Nat)-2)=1 := by
  have t := r.small.1
  have e := edges v (by omega)
  have z := qrec v r ((n:Int)-↑(p/2:Nat)-2)
  have a : start p 1=p/2 := by simp [start]
  rw [quotientOff v r ((n:Int)-↑(p/2:Nat)-2+↑(p*1:Nat)) (by rw [a,Nat.mul_one];omega),a,
    show (n:Int)-↑(p/2:Nat)-2+↑(p/2:Nat)=n-2 by omega,Int.natCast_one,
    show (n:Int)-2+1=n-1 by omega] at z
  change _=(Crank.adjusted v p).n ((n:Int)-2)-(Crank.adjusted v p).n ((n:Int)-1)+0 at z
  rw [correction v p u _ (by omega),correction v p u _ (by omega),e.2.1,e.2.2] at z
  unfold ind at z
  split at z <;> split at z <;> split at z <;> split at z <;> omega

theorem modifiedEleven (v : 2≤n) (r : n%11=6) (g : Crank.Op.Support11) :
    uniformStep (Crank.Tail.family v 11 1) (Fibre.width (11/2) 1) 1 := by
  have e (i : Int) :
      num (Crank.adjusted v 11).toEnum (fun x => (Crank.adjusted v 11).wt x%11=i%11)=
      ((parts n).length / 11 : Nat) := by
    rw [←Crank.crankUniform11 g n r i]
    apply byTerms
    intro x _
    change ind (Crank.modified 11 x%↑(11:Nat)=_) = ind (_=_)
    rw [Crank.unchanged _ _ v];rfl
  intro i
  exact (e i).trans (e (i+1)).symm

theorem crankAttainment (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6))
    (d : 130≤n → Decreasing v) :
    Simultaneous (Crank.ordinary v) h (crankE k) := by
  have r : row (period h) 1 n := by unfold row period;omega
  have a : period h/2=h := by unfold period;omega
  have u : uniformStep (Crank.Tail.family v (period h) 1) (Fibre.width (period h/2) 1) 1 := by
    by_cases y : h=5
    · subst h;exact modifiedEleven v (by omega) Crank.Op.support11
    · exact fiveSeven v r (by unfold period;omega)
  obtain ⟨f,w,t,y,z⟩ := Crank.Tail.complete v r d u
  have endpt := modifiedEnd v (period h) r (by unfold period;omega)
  rw [a] at w endpt
  refine crankMinima v pos prog _ f w t (Int.le_of_eq endpt.symm) ?_ ?_
  · intro j
    have b := (y (by unfold deficit;omega)).2
    exact Int.le_of_eq b.symm
  · split
    · have := (y (by unfold deficit;omega)).1
      omega
    · exact Int.le_trans (z (by unfold deficit;omega)) (by omega)

#print axioms modifiedEnd
#print axioms modifiedEleven
#print axioms crankAttainment
end
end OPAC.Variation.Perm
