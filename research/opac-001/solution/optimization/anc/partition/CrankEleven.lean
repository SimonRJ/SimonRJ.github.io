import CrankFinal
/-! Direct verification of crank uniformity at 11 for every listed
size below 130, without any imported dissection. -/
namespace OPAC.Crank.Tail
open Fibre

def residueSum (n : Nat) : Nat → Nat → Int
| 0,_ => 0
| f+1,m => if n<m then 0 else mass n m+residueSum n f (m+11)

def checkEleven (n : Nat) :=
  (List.range 11).all fun i => decide
    (residueSum n (n+1) i + residueSum n (n+1) (11-i)=(↑(part n / 11):Int))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 10000000 in
theorem batch11 : ∀ i : Fin 12, checkEleven (11*i.val+6)=true := by decide +kernel

variable {n : Nat}

theorem sumSpec (v : 2≤n) (l : n<130) (k m : Nat) (b : n<m+k) :
    residueSum n k m=upperRow (ordinary v) 11 m := by
  induction k generalizing m with
  | zero => rw [residueSum,rowZero _ _ _ (by intro x;have := topBound v x;omega)]
  | succ k ih =>
    rw [residueSum]
    split
    · rw [rowZero _ _ _ (by intro x;have := topBound v x;omega)]
    · rw [ih _ (by omega),Int.natCast_add,massSpec _ _ l,M]
      simp only [Int.toNat_natCast,dite_eq_left v,show ((11:Nat):Int)=11 by rfl]
      have t := consecutiveUpper (ordinary v) 11 m (by decide)
      omega

theorem countResidue (v : 2≤n) (i : Int) (e : 0≤i) (b : i<11) :
    num (ordinary v).toEnum (fun x => (ordinary v).wt x%11=i)=
    upperRow (ordinary v) 11 i+upperRow (ordinary v) 11 (11-i) := by
  let A := ordinary v
  unfold num upperRow num
  rw [changeVar A.toEnum A.toEnum A.refl
    (fun x => ind (11-i≤A.wt x ∧ A.wt x%11=(11-i)%11)),←totalAdd]
  apply byTerms
  intro x _
  change ind (A.wt x%11=i)=ind (i≤A.wt x ∧ A.wt x%11=i%11) +
    ind (11-i≤A.wt (A.rev x) ∧ A.wt (A.rev x)%11=(11-i)%11)
  rw [A.flip]
  unfold ind
  split <;> split <;> split <;> omega

theorem full11 (v : 2≤n) (r : n%11=6) (l : n<130) (j : Int) :
    num (ordinary v).toEnum (fun x => (ordinary v).wt x%11=j%11)=↑(part n/11) := by
  have t := batch11 ⟨n/11,by omega⟩
  dsimp only at t
  rw [show 11*(n/11)+6=n by omega] at t
  let i := (j%11).toNat
  have u : i<11 := by unfold i;omega
  have a := of_decide_eq_true (List.all_eq_true.mp t i (List.mem_range.mpr u))
  rw [sumSpec v l _ _ (by omega),sumSpec v l _ _ (by omega),Int.natCast_sub (by omega),
    show ((11:Nat):Int)=11 by rfl,←countResidue v _ (by omega) (by omega),
    show (i:Int)=j%11 by unfold i;omega] at a
  exact a

theorem smallEleven (v : 2≤n) (r : n%11=6) (l : n<130) :
    uniformStep (adjusted v 11) 11 1 := by
  have g (i : Int) : num (adjusted v 11).toEnum (fun x => (adjusted v 11).wt x%11=i%11)=
      ↑(part n/11) := by
    rw [←full11 v r l i]
    apply byTerms
    intro x _
    exact congrArg ind (congrArg (fun z : Int => z=i%11) (unchanged 11 x v))
  intro j
  exact (g j).trans (g (j+1)).symm

theorem finiteSmall {p b : Nat} (v : 2≤n) (r : row p b n) (l : n<130) :
    uniformStep (family v p b) (Fibre.width (p/2) b) b := by
  by_cases e : p=11
  · subst p
    have a : b=1 ∧ n%11=6 := by unfold row at r;omega
    rw [a.1];exact smallEleven v a.2 l
  · exact fiveSeven v r e

#print axioms smallEleven
#print axioms finiteSmall
end OPAC.Crank.Tail
