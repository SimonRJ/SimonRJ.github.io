import TailDilate
import TailThousand

/-! The first Dyson recurrence leaves three error terms after two
differences. Discard the favourable middle one and bound each of
the other two by P r. The two-copy injection absorbs their sum. -/
namespace OPAC.Tail

theorem pMonotone (i r : Nat) (h : i≤r) : P i≤P r := by
  induction r with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ r ih =>
    by_cases b : i=r+1
    · rw [b];exact Nat.le_refl _
    · have u := ih (by omega)
      rw [bareCount]
      omega

theorem aboveBound (n m r : Nat) (hm : 0<m) (hr : n-1-m≤r) :
    (above n m).length≤P r := by
  by_cases b : m<n
  · have e := recAbove n m b
    have p := pMonotone _ _ hr
    omega
  rw [noAbove n m (by omega) hm]
  simp

theorem firstDropOfBound (N m r : Nat) (d : N-2*m-5≤r) (h : 3≤N-1-m)
    (g : 2*P r≤(targets (N-1-m)).length) : ordinary N (m+1)≤ordinary N m := by
  let t := N-1-m
  have a := recAbove N m (by omega)
  change (above N m).length+(above t (m+3)).length=P t at a
  have b := recAbove N (m+1) (by omega)
  have c := recAbove N (m+2) (by omega)
  have x := rankSplit N m
  have y := rankSplit N (m+1)
  rw [show m+1+1=m+2 by omega] at y
  rw [show N-1-(m+1)=t-1 by omega] at b
  rw [show N-1-(m+2)=t-2 by omega] at c
  have e := aboveBound t (m+3) r (by omega) (by omega)
  have f := aboveBound (t-2) (m+2+3) r (by omega) (by omega)
  change 2*P r≤(targets t).length at g
  have i := secondDifference t (by omega)
  unfold ordinary
  omega

theorem firstDrop (N m r : Nat) (u : 1≤r) (d : N-2*m-5≤r)
    (h : 2*r+12≤N-1-m) : ordinary N (m+1)≤ordinary N m :=
  firstDropOfBound N m r d (by omega) (twicePartitions r (N-1-m) u h)

theorem outerThirds (N m : Nat) (h : 39≤N) (u : N+3≤3*m) (r : m≤N-3) :
    ordinary N (m+1)≤ordinary N m := by
  by_cases b : N/2≤m
  · exact outerHalf N m h b r
  exact firstDrop N m (max 1 (N-2*m-5)) (by omega) (by omega) (by omega)

def CenterRanks (N : Nat) := ∀ m : Nat, 3*m<N+3 → ordinary N (m+1)≤ordinary N m

theorem thirdRanks (N : Nat) (hyp : 1000<N → CenterRanks N) :
    39≤N → RankDecreasing N := by
  intro h
  by_cases b : N≤1000
  · exact rankThroughThousand N h b
  intro m r
  by_cases u : N+3≤3*m
  · exact outerThirds N m h u r
  · exact hyp (by omega) m (by omega)

theorem thirdAction (N p : Nat) (ok : admissible N p)
    (hyp : 1000<N → CenterRanks N) :
    ∃ u, Fibre.Laws (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 u :=
  actionAll N p ok (thirdRanks N hyp)

#print axioms firstDrop
#print axioms outerThirds
#print axioms thirdRanks
#print axioms thirdAction
end OPAC.Tail
