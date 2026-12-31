import TailSmall

/-! First central drop for the initial progression entries where
the asymptotic rank monotonicity theorem applies. -/
namespace OPAC.Tail

def firstTest (N h : Nat) := decide (aNum N h - aNum N (h+1)≥(sNum N:Int)+2)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem middleTable :
    (∀ k : Fin 15, firstTest (5*k.val+39) 2=true) ∧
    (∀ k : Fin 11, firstTest (7*k.val+40) 3=true) := by
  decide +kernel

theorem firstCentralDrop (N p : Nat) (ok : admissible N p) (h : 39≤N) (b : N<111) :
    (s N:Int)+2≤a N (p/2) - a N (p/2+1) := by
  have u : firstTest N (p/2)=true := by
    rcases ok with ⟨rfl,q⟩|⟨rfl,q⟩
    · have e := middleTable.1 ⟨(N-39)/5,by omega⟩
      change firstTest (5*((N-39)/5)+39) 2=true at e
      rwa [show 5*((N-39)/5)+39=N by omega] at e
    · have e := middleTable.2 ⟨(N-40)/7,by omega⟩
      change firstTest (7*((N-40)/7)+40) 3=true at e
      rwa [show 7*((N-40)/7)+40=N by omega] at e
  unfold firstTest at u
  rw [aNumSpec _ _ (by omega),aNumSpec _ _ (by omega),sNumSpec] at u
  exact of_decide_eq_true u

theorem firstCentralEstimate (N p : Nat) (ok : admissible N p)
    (h : 39≤N) (hyp : RankDecreasing N)
    (w : (s N:Int)+2≤a N (p/2)-a N (p/2+1)) :
    (s N:Int)+2≤centred N p 0 := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  have v := positiveSide N p hp h hyp ((↑(p/2):Int)+1) (by omega)
  unfold centred
  rw [show 0-(↑(p/2):Int)=(↑(p/2):Int)+1-p by omega,atRank N p (p/2) hp]
  omega

theorem middleAction (N p : Nat) (ok : admissible N p) (h : 39≤N) (b : N<111)
    (hyp : RankDecreasing N) :
    ∃ u, Fibre.Laws (rankWorld N (by omega)) (p/2) 1 u := by
  apply actionFromCentre N p ok _ (nonnegQuotient N p ok h hyp)
  have := firstCentralEstimate N p ok h hyp (firstCentralDrop N p ok h b)
  omega

#print axioms firstCentralDrop
#print axioms middleAction
end OPAC.Tail
