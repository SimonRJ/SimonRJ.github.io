import ExampleSelected
/-! Changing the signed matching, as opposed to renumbering ports,
    can change the support. A transposition at size nine suffices. -/
namespace OPAC.Port.Audit
set_option maxHeartbeats 2000000
def old : Match (pureP false 9 (0+inc false)) (pureC false (0+inc false)) :=
  ⟨at9 0,by intro x h;exact (labelledMatch false 9 (0+inc false) (by simp [good])).spec x h⟩
attribute [local irreducible] at9

def changeTarget (x : Label) :=
  if x=([8,1],2) then ([4,4,1],2) else
  if x=([4,4,1],2) then ([8,1],2) else x

theorem preserves (x : Label) (h : pureP false 9 (0+inc false) x) :
    pureP false 9 (0+inc false) (changeTarget x) ∧ changeTarget (changeTarget x)=x ∧
      pureC false (0+inc false) (changeTarget x)%2=pureC false (0+inc false) x%2 := by
  by_cases a : x=([8,1],2)
  · subst x;unfold pureP;decide +kernel
  by_cases b : x=([4,4,1],2)
  · subst x;unfold pureP;decide +kernel
  simp [changeTarget,a,b]
  simpa using h

def swapMatching (m : Match (pureP false 9 (0+inc false)) (pureC false (0+inc false))) : Match (pureP false 9 (0+inc false)) (pureC false (0+inc false)) :=
  transport _ _ _ _ changeTarget changeTarget preserves
    (fun x h => ⟨(preserves x h).1,(preserves x h).2.1⟩) m

def alternative := swapMatching old

def supports (m : Match (pureP false 9 (0+inc false)) (pureC false (0+inc false))) (x y : Shape) :=
  ∃ i : Nat, i<5 ∧ (m.run (x,i)).1=y

theorem changedSupport : supports alternative [7,2] [4,4,1] ∧ ¬supports old [7,2] [4,4,1] := by
  constructor
  · refine ⟨0,by decide,?_⟩
    have e := congrArg (fun w => (changeTarget w).1) cell0_00
    exact e.trans (by decide +kernel)
  · rintro ⟨i,g,e⟩
    have h : ∀ y ∈ (List.range 5).map (fun j => at9 0 ([7,2],j)), y.1≠[4,4,1] := by
      rw [firstRow]
      decide +kernel
    exact h (at9 0 ([7,2],i)) (List.mem_map.mpr ⟨i,List.mem_range.mpr g,rfl⟩) e

#print axioms changedSupport
end OPAC.Port.Audit
