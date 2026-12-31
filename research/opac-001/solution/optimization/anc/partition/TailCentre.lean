import TailQuotient
import Slots

/-! Convert from starts of intervals to the midpoint indexing of
Fibre.expand. At the central coefficient we use the strict chosen
drop and, separately, the final unit drop. -/
namespace OPAC.Tail

def centred (N p : Nat) (j : Int) := C N p (j - (↑(p/2) : Int))

theorem convertWindow (c : Int → Int) (x : Int) (l : Nat) :
    window c x l = Fibre.total (List.range l) (fun i : Nat => c (x-i)) := by
  induction l with
  | zero => simp [window]
  | succ l ih =>
    rw [window,ih]
    simp [Fibre.total,List.range_succ,List.sum_append]

theorem convertCentred (N p : Nat) (hp : p=5 ∨ p=7) :
    A N = Fibre.expand (p/2) 1 (centred N p) := by
  funext x
  rw [←convolution N p hp x,convertWindow,Fibre.expand,show 2*(p/2)+1=p by omega]
  apply Fibre.byTerms
  intro i _
  unfold centred Fibre.shift
  rw [Int.mul_one,show x-((i:Int)-↑(p/2))-↑(p/2)=x-i by omega]

theorem moveRight (N p : Nat) (hp : p=5 ∨ p=7) (hn : 39≤N)
    (hyp : RankDecreasing N) {x y : Int} (b : 1≤x+p)
    (xy : x≤y) (r : x%p=y%p) : C N p y ≤ C N p x := by
  let k := ((y-x)/p).toNat
  have w := follow N p hp hn hyp x b k
  have u : x+(k:Int)*p=y := by
    unfold k
    rcases hp with rfl|rfl <;> omega
  rw [u] at w
  exact w

theorem endValue (N p : Nat) (hp : p=5 ∨ p=7) (hi : 4≤N) :
    C N p ((N:Int)-1-p) = 1 := by
  have k := atRank N p (N-2) hp
  rw [show ((N-2:Nat):Int)+1-p=(N:Int)-1-p by omega,
    show N-2+1=N-1 by omega,finalDrop _ hi,zeroRight N p hp hi (((N-2:Nat):Int)+1) (by omega)] at k
  omega

theorem penultimateValue (N p : Nat) (hp : p=5 ∨ p=7) (hn : 39≤N) :
    C N p ((N:Int)-1-2*p) = if p=5 then 3 else 4 := by
  have k := atRank N p (N-2-p) hp
  rw [show ((N-2-p:Nat):Int)+1-p=(N:Int)-1-2*p by omega,
    show ((N-2-p:Nat):Int)+1=(N:Int)-1-p by omega,
    show N-2-p+1=N-1-p by omega, (nearDrop _ _ hp hn).1,
    (nearDrop _ _ hp hn).2,endValue N p hp (by omega)] at k
  split <;> split at k <;> omega

/-- The right-hand interior indices in the sharp spread argument. -/
theorem interior (N p : Nat) (hp : p=5 ∨ p=7) (hn : 39≤N)
    (hyp : RankDecreasing N) (x : Int) (h : -(↑(p/2):Int)≤x)
    (u : x≤(N:Int)-1-2*p) (r : x%p=((N:Int)-1)%p) :
    (if p=5 then 3 else 4) ≤ C N p x := by
  rw [←penultimateValue N p hp hn]
  apply moveRight N p hp hn hyp _ u
  · rcases hp with rfl|rfl <;> omega
  · rcases hp with rfl|rfl <;> omega

def admissible (N p : Nat) := (p=5 ∧ N%5=4) ∨ (p=7 ∧ N%7=5)

theorem atCentre (N p : Nat) (ok : admissible N p) (hi : 16000≤N)
    (hyp : RankDecreasing N) : (s N:Int)+2 ≤ centred N p 0 := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  have h : 39≤N := by omega
  obtain ⟨v,w,r,_⟩ := firstIndex N p hp hi
  let m := chosen N p
  have l : N/2≤m := v
  have u : m<N/2+p := w
  have res : m%p=p/2 := r
  have b : C N p ((m:Int)+1-p) ≤ centred N p 0 := by
    unfold centred
    apply moveRight N p hp h hyp
    all_goals rcases hp with rfl|rfl <;> omega
  have f : C N p ((N:Int)-1-p) ≤ C N p ((m:Int)+1) := by
    apply moveRight N p hp h hyp
    all_goals rcases ok with ⟨rfl,q⟩|⟨rfl,q⟩ <;> omega
  rw [endValue N p hp (by omega)] at f
  rw [atRank N p m hp] at b
  have d : a N m-a N (m+1) > s N := by
    obtain ⟨_,_,e,z⟩ := chosenDrop N p hp hi
    exact e.symm ▸ z
  omega

#print axioms convertCentred
#print axioms interior
#print axioms atCentre
end OPAC.Tail
