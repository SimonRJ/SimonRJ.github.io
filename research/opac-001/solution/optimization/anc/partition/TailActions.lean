import TailWorld
import IntervalActions

/-! The rank-theorem input is isolated explicitly as RankDecreasing.
The last two conclusions concern actual lists of positive parts,
with the specified weight and conjugation. -/
namespace OPAC.Tail

theorem nonnegQuotient (N p : Nat) (ok : admissible N p) (hi : 39≤N)
    (hyp : RankDecreasing N) (i : Int) : 0≤centred N p i := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  by_cases b : 0≤i
  · exact positiveSide N p hp hi hyp _ (by omega)
  · rw [←symmetry N p ok (by omega) i]
    exact positiveSide N p hp hi hyp _ (by omega)

/-- The symmetric interior range, including the middle. -/
theorem interiorBoth (N p : Nat) (ok : admissible N p) (hn : 39≤N)
    (hyp : RankDecreasing N) (x : Int) (l : 2-(N:Int)+p≤x)
    (u : x≤(N:Int)-1-2*p) (r : x%p=((N:Int)-1)%p) :
    (if p=5 then 3 else 4) ≤ C N p x := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  by_cases h : -(↑(p/2):Int)≤x
  · exact interior N p hp hn hyp x h u r
  have e := symmetry N p ok (by omega) (x+↑(p/2))
  unfold centred at e
  rw [show -(x+↑(p/2))-(↑(p/2):Int)=1-p-x by omega,Int.add_sub_cancel] at e
  rw [←e]
  apply interior N p hp hn hyp
  all_goals rcases ok with ⟨rfl,q⟩|⟨rfl,q⟩ <;> omega

theorem layoutFromCentre (N p : Nat) (ok : admissible N p) (hi : 4≤N)
    (nn : ∀ i, 0≤centred N p i) (enough : (s N:Int)≤centred N p 0) :
    Fibre.Intervals (rankWorld N hi) (p/2) 1 := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  exact (Fibre.criterion _ _ _ (by decide) (centredFinite N p ok hi)
    (worldExpansion N p hi hp)).mpr ⟨nn,by rw [fixed];exact enough⟩

theorem actionFromCentre (N p : Nat) (ok : admissible N p) (hi : 4≤N)
    (nn : ∀ i, 0≤centred N p i) (enough : (s N:Int)≤centred N p 0) :
    ∃ u, Fibre.Laws (rankWorld N hi) (p/2) 1 u := by
  obtain ⟨Y,B,⟨d⟩⟩ := layoutFromCentre N p ok hi nn enough
  exact ⟨_,Fibre.turnLaws d⟩

theorem largeIntervals (N p : Nat) (ok : admissible N p) (hi : 16000≤N)
    (hyp : RankDecreasing N) :
    Fibre.Intervals (rankWorld N (by omega)) (p/2) 1 :=
  layoutFromCentre N p ok _ (nonnegQuotient N p ok (by omega) hyp)
    (by have := atCentre N p ok hi hyp;omega)

theorem largeAction (N p : Nat) (ok : admissible N p) (hi : 16000≤N)
    (hyp : RankDecreasing N) :
    ∃ u, Fibre.Laws (rankWorld N (by omega)) (p/2) 1 u :=
  actionFromCentre N p ok _ (nonnegQuotient N p ok (by omega) hyp)
    (by have := atCentre N p ok hi hyp;omega)

#print axioms interiorBoth
#print axioms largeIntervals
#print axioms largeAction
end OPAC.Tail
