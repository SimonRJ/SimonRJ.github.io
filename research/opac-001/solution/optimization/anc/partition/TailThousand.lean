import TailComplete
import TailBatch

/-! No external monotonicity hypothesis is used through size 1000.
Above that cutoff the high ranks are handled by deleting the first
row. The remaining hypothesis concerns only the inner half. -/
namespace OPAC.Tail

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
theorem thousandTable : Packed.tableTest 1001=true := by decide +kernel

theorem rankThroughThousand (N : Nat) (h : 39≤N) (b : N≤1000) :
    RankDecreasing N := Packed.verified thousandTable h (by omega)

theorem outerHalf (N m : Nat) (h : 39≤N) (u : N/2≤m) (r : m≤N-3) :
    ordinary N (m+1)≤ordinary N m := by
  by_cases b : m+4≤N
  · have e := highOrdinary N m u b
    have w := secondDifference (N-1-m) (by omega)
    unfold g at e
    omega
  · rw [show m=N-3 by omega,show N-3+1=N-2 by omega,ordinary,gap N (by omega)]
    simp [ordinary]

def InnerRanks (N : Nat) := ∀ m : Nat, m<N/2 → ordinary N (m+1)≤ordinary N m

theorem reducedRanks (N : Nat) (hyp : 1000<N → InnerRanks N) :
    39≤N → RankDecreasing N := by
  intro h
  by_cases b : N≤1000
  · exact rankThroughThousand N h b
  intro m r
  by_cases u : N/2≤m
  · exact outerHalf N m h u r
  · exact hyp (by omega) m (by omega)

theorem actionThousand (N p : Nat) (ok : admissible N p) (b : N≤1000) :
    ∃ u, Fibre.Laws (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 u :=
  actionAll N p ok (fun h => rankThroughThousand _ h b)

theorem reducedAction (N p : Nat) (ok : admissible N p)
    (hyp : 1000<N → InnerRanks N) :
    ∃ u, Fibre.Laws (rankWorld N (by unfold admissible at ok;omega)) (p/2) 1 u :=
  actionAll N p ok (reducedRanks N hyp)

#print axioms thousandTable
#print axioms rankThroughThousand
#print axioms outerHalf
#print axioms actionThousand
#print axioms reducedAction
end OPAC.Tail
