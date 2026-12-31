import TailMiddle
import TailFast
import TailTight

/-! Full central coefficient estimate for both progressions.
All finite checks are proved in Lean kernel arithmetic. The only
external hypothesis for n≥39 is the ordinary rank monotonicity
inequality of Bringmann, Man and Rolen. -/
namespace OPAC.Tail

def secondTest (N p : Nat) := Packed.check N (N-1-chosen N p)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 1000000 in
theorem secondTable :
    (∀ k : Fin 158, secondTest (5*k.val+114) 5=true) ∧
    (∀ k : Fin 113, secondTest (7*k.val+117) 7=true) := by
  decide +kernel

theorem secondOK (N p : Nat) (ok : admissible N p) (b : 111≤N) (c : N<902) :
    secondTest N p=true := by
  rcases ok with ⟨rfl,q⟩|⟨rfl,q⟩
  · have e := secondTable.1 ⟨(N-114)/5,by omega⟩
    change secondTest (5*((N-114)/5)+114) 5=true at e
    rwa [show 5*((N-114)/5)+114=N by omega] at e
  · have e := secondTable.2 ⟨(N-117)/7,by omega⟩
    change secondTest (7*((N-117)/7)+117) 7=true at e
    rwa [show 7*((N-117)/7)+117=N by omega] at e

theorem middleFirst (N p : Nat) (hp : p=5 ∨ p=7) (hi : 111≤N) :
    N/2≤chosen N p ∧ chosen N p<N/2+p ∧ chosen N p%p=p/2 := by
  unfold chosen index
  rcases hp with rfl|rfl <;> omega

theorem fullChosenDrop (N p : Nat) (ok : admissible N p) (b : 111≤N) :
    a N (chosen N p)-a N (chosen N p+1)>s N := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  obtain ⟨v,w,_⟩ := middleFirst N p hp b
  rw [highModified _ _ v (by omega)]
  by_cases c : N<902
  · exact Packed.checked c (by omega) (secondOK N p ok b c)
  · exact tightTail _ _ (by omega) (by omega)

theorem upperCentre (N p : Nat) (ok : admissible N p) (hi : 111≤N)
    (hyp : RankDecreasing N) : (s N:Int)+2 ≤ centred N p 0 := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  have h : 39≤N := by omega
  obtain ⟨v,w,r⟩ := middleFirst N p hp hi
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
  have d : a N m-a N (m+1) > s N := fullChosenDrop N p ok hi
  omega

theorem centralEstimate (N p : Nat) (ok : admissible N p)
    (bmr : 39≤N → RankDecreasing N) :
    if N≤2*p+p/2+2 then centred N p 0=s N else (s N:Int)+2≤centred N p 0 := by
  by_cases low : N<39
  · exact smallCentre N p ok low
  have b : 39≤N := by omega
  rw [ite_eq_right (by unfold admissible at ok;omega)]
  by_cases middle : N<111
  · exact firstCentralEstimate N p ok b (bmr b) (firstCentralDrop N p ok b middle)
  · exact upperCentre N p ok (by omega) (bmr b)

theorem equalityCases (N p : Nat) (ok : admissible N p)
    (bmr : 39≤N → RankDecreasing N) :
    centred N p 0=s N ↔
      (p=5 ∧ (N=4 ∨ N=9 ∨ N=14)) ∨ (p=7 ∧ (N=5 ∨ N=12 ∨ N=19)) := by
  have q := centralEstimate N p ok bmr
  unfold admissible at ok
  split at q <;> omega

theorem interiorAll (N p : Nat) (ok : admissible N p)
    (bmr : 39≤N → RankDecreasing N) (x : Int) (l : 2-(N:Int)+p≤x)
    (u : x≤(N:Int)-1-2*p) (r : x%p=((N:Int)-1)%p) :
    2 ≤ C N p x := by
  by_cases b : N<39
  · exact smallInterior N p ok b x l u r
  have t := interiorBoth N p ok (by omega) (bmr (by omega)) x l u r
  split at t <;> omega

theorem coefficients (N p : Nat) (ok : admissible N p)
    (bmr : 39≤N → RankDecreasing N) :
    (∀ i, 0≤centred N p i) ∧ (s N:Int)≤centred N p 0 := by
  constructor
  · by_cases low : N<39
    · exact smallPositive N p ok low
    · exact nonnegQuotient N p ok (by omega) (bmr (by omega))
  · have e := centralEstimate N p ok bmr
    split at e <;> omega

theorem intervalsAll (N p : Nat) (ok : admissible N p)
    (bmr : 39≤N → RankDecreasing N) :
    Fibre.Intervals (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 :=
  layoutFromCentre N p ok _ (coefficients N p ok bmr).1 (coefficients N p ok bmr).2

theorem actionAll (N p : Nat) (ok : admissible N p)
    (bmr : 39≤N → RankDecreasing N) :
    ∃ u, Fibre.Laws (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 u :=
  actionFromCentre N p ok _ (coefficients N p ok bmr).1 (coefficients N p ok bmr).2

#print axioms secondTable
#print axioms fullChosenDrop
#print axioms centralEstimate
#print axioms equalityCases
#print axioms interiorAll
#print axioms intervalsAll
#print axioms actionAll
end OPAC.Tail
