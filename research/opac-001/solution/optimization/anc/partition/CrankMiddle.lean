import CrankQuotient
import CrankFinite
import TailTight
/-! Only comparisons beginning at m=2 are needed from
the ordinary crank comparison of Ji and Zang. -/
namespace OPAC.Crank.Tail
open OPAC.Fibre OPAC.Variation.Perm
noncomputable section
variable {p b n : Nat}

def family (v : 2≤n) (p b : Nat) :=
  if b=1 then adjusted v p else ordinary v

def Decreasing (v : 2≤n) :=
  ∀ m : Int, 2≤m → m+2≤n → (ordinary v).n (m+1)≤(ordinary v).n m

theorem row.small (r : row p b n) :
    (p=5 ∨ p=7 ∨ p=11) ∧ (b=1 ∨ b=2) := by unfold row at r;omega

theorem chosenLarge (r : row p b n) (h : 130≤n) :
    OPAC.Tail.g (n-chosen p b n)>OPAC.Tail.s n := by
  by_cases u : n<902
  · exact range r h u
  · have q := bounds r h
    exact OPAC.Tail.tightTail n _ (by omega) (by omega)

theorem topBound (v : 2≤n) (x : Port.Part n) : (ordinary v).wt x≤n := by
  change crank x.val≤n
  have s := x.property.2
  unfold crank
  split
  · have := OPAC.Tail.widthSum x.val;omega
  · have := OPAC.Tail.lengthSum x.property.1
    have := List.length_filter_le (fun i => decide (ones x.val<i)) x.val
    omega

theorem above (v : 2≤n) (m : Int) (h : n<m) : (ordinary v).n m=0 := by
  unfold World.n num
  rw [byTerms _ (g:=fun _ => 0) (fun x _ => no (by have := topBound v x;omega)),
    totalConst,Int.mul_zero]

theorem edges (v : 2≤n) (h : 4≤n) :
    (ordinary v).n n=1 ∧ (ordinary v).n (n-1)=0 ∧ (ordinary v).n (n-2)=1 := by
  have g (a : Nat) (e : a≤2) :
      (ordinary v).n ((n:Int)-a)=(OPAC.Tail.bare a).length := by
    rw [←Int.natCast_sub (show a≤n by omega),high v (by omega) (by omega),Nat.sub_sub_self (by omega)]
  have z := g 0 (by omega)
  rw [Int.natCast_zero,Int.sub_zero] at z
  exact ⟨z,g 1 (by omega),g 2 (by omega)⟩

theorem correction (v : 2≤n) (p : Nat) (h : p<n) (m : Int) (l : 0≤m) :
    (adjusted v p).n m=(ordinary v).n m-ind ((n:Int)=m)+ind ((n:Int)-p=m) := by
  rw [crankRestore v p]
  unfold restoreTerm
  rw [no (show -(n:Int)≠m by omega),no (show -((n:Int)-p)≠m by omega)]
  omega

theorem firstGap (v : 2≤n) (p : Nat) (hp : p=5 ∨ p=7 ∨ p=11) (h : 44≤n) :
    1≤(ordinary v).n ((n:Int)-p-1)-(ordinary v).n ((n:Int)-p) := by
  have c := drop (m:=n-p-1) v (by omega) (by omega)
  rw [show ((n-p-1:Nat):Int)=n-(p:Int)-1 by omega,
      show (n:Int)-p-1+1=(n:Int)-p by omega,
      show n-(n-p-1)=p+1 by omega] at c
  rw [c]
  rcases hp with rfl|rfl|rfl <;> decide +kernel

theorem adjustedDecreasing (v : 2≤n) (p : Nat) (hp : p=5 ∨ p=7 ∨ p=11) (h : 44≤n)
    (d : Decreasing v) (m : Int) (l : 2≤m) :
    (adjusted v p).n (m+1)≤(adjusted v p).n m := by
  rw [correction v p (by omega) m (by omega),correction v p (by omega) (m+1) (by omega)]
  obtain ⟨a,b,_⟩ := edges v (by omega)
  by_cases c : n-(p:Int)=m+1
  · have g := firstGap v p hp h
    rw [show m=n-(p:Int)-1 by omega,show (n:Int)-p-1+1=(n:Int)-p by omega]
    simp [ind];split <;> omega
  rw [no c]
  by_cases y : m+2≤n
  · have g := d m l y
    rw [no (show (n:Int)≠m+1 by omega),no (show (n:Int)≠m by omega)]
    unfold ind;split <;> omega
  rw [no (show (n:Int)-p≠m by omega)]
  rcases (show m=(n:Int)-1 ∨ m=n ∨ n<m by omega) with e|e|e
  · rw [e,show (n:Int)-1+1=n by omega,b,a,yes rfl,no (show (n:Int)≠n-1 by omega)];omega
  · rw [e,above v _ (by omega),a,no (show (n:Int)≠n+1 by omega),yes rfl];omega
  · rw [above v _ e,above v _ (by omega),no (show (n:Int)≠m by omega),
        no (show (n:Int)≠m+1 by omega)];omega

theorem twoDecreasing (v : 2≤n) (h : 44≤n) (d : Decreasing v) (m : Int) (l : 2≤m) :
    (ordinary v).n (m+2)≤(ordinary v).n m := by
  by_cases c : m+3≤n
  · rw [show m+2=m+1+1 by omega];exact Int.le_trans (d (m+1) (by omega) (by omega)) (d m l (by omega))
  by_cases t : m+2=n
  · obtain ⟨a,_,b⟩ := edges v (by omega)
    rw [t,a,show m=(n:Int)-2 by omega,b];omega
  · rw [above v _ (by omega)]
    exact numPos _ _

theorem stepDecreasing (v : 2≤n) (r : row p b n) (h : 44≤n) (d : Decreasing v)
    (m : Int) (l : 2≤m) : (family v p b).n (m+b)≤(family v p b).n m := by
  obtain ⟨a,t|t⟩ := r.small
  · subst b;exact adjustedDecreasing v p a h d m l
  · subst b;exact twoDecreasing v h d m l

theorem selected (v : 2≤n) (r : row p b n) (h : 130≤n) :
    let m := chosen p b n
    (ordinary v).n m - (ordinary v).n (m+1)>OPAC.Tail.s n := by
  have a := bounds r h
  dsimp only
  rw [drop v a.1 (by omega)]
  exact chosenLarge r h

theorem selectedFamily (v : 2≤n) (r : row p b n) (h : 130≤n) (d : Decreasing v) :
    let m := chosen p b n
    (family v p b).n m - (family v p b).n (m+b)>OPAC.Tail.s n := by
  have a := bounds r h
  have t := selected v r h
  obtain ⟨q,g|g⟩ := r.small
  · subst b
    change (adjusted v p).n (chosen p 1 n) - (adjusted v p).n (chosen p 1 n+1)>_
    rw [modDrop v a.1 (by omega)]
    exact chosenLarge r h
  · subst b
    have u := d (chosen p 2 n+1) (by omega) (by omega)
    change (ordinary v).n (chosen p 2 n) - (ordinary v).n (chosen p 2 n+2)>_
    rw [show (chosen p 2 n:Int)+2=chosen p 2 n+1+1 by omega];dsimp only at t;omega

#print axioms chosenLarge
#print axioms selected
#print axioms stepDecreasing
#print axioms selectedFamily
end
end OPAC.Crank.Tail
