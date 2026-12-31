import Main
namespace OPAC.Port
variable {s : Bool} {n : Nat} {r : Int}

-- The support relation alone controls both directions, even if multiplicities change.
theorem supportLaw (L K : RL s n r) (e : L.edge=K.edge) :
    (divide L).go=(divide K).go ∧ (divide L).undo=(divide K).undo := by
  have g : (divide L).go=(divide K).go :=
    funext (Pick.invariant L K (zero s) (zero s) _ priorityInj e)
  refine ⟨g,?_⟩
  funext b
  have h := (divide L).left ((divide K).undo b)
  rw [g,(divide K).right] at h
  exact h

theorem independentLabels (L K : RL s n r)
    (leftLabels : Fiber s n r → Ports s → Ports s)
    (rightLabels : Fiber s n (r+1) → Ports s → Ports s)
    (onto : ∀ x j, ∃ i, leftLabels x i=j)
    (commute : ∀ x i, let y := L.f (x,leftLabels x i)
                      K.f (x,i)=(y.1,rightLabels y.1 y.2)) :
    (divide K).go=(divide L).go ∧ (divide K).undo=(divide L).undo :=
  supportLaw _ _ (Lift.invariant L K leftLabels onto
    (fun x i => by rw [commute]))

#print axioms supportLaw
#print axioms independentLabels
end OPAC.Port
