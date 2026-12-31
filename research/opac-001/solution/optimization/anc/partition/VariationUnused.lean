import DissectFree

/-! The finite target test is sufficient for the semantic disjointness
conditions. At positive difference every possible sink adds at least
two ones, so neither the empty shape nor a single one is hit. -/
namespace OPAC.Core.Charges.Comp.LP

theorem freeMissing {d : Int} {s : Shape} (w : Int) (hd : 0<d) (u : s=[] ∨ s=[1]) :
    IsPart s ∧ Odd.missing d w s := by
  have l : s.length≤1 := by rcases u with rfl|rfl <;> decide
  constructor
  · rcases u with rfl|rfl <;> decide
  · apply Odd.noRoute (by omega)
    · rcases u with rfl|rfl <;> simp <;> omega
    · intro z t _ _ e
      rw [sink,ite_eq_right (by omega),Prod.mk.injEq] at e
      rw [←e.2,Crank.add,List.length_append,List.length_replicate] at l
      omega

theorem free_sound (p e : Bool) (j t : Int) (y : Ticket) (a : free e y)
    (b : bg (tp p e y.1) (ta e y.1) y.2.1=j) (w : wt y.2=tt e y.1 t) :
    unused p e j t y ∧ ¬farMark y := by
  by_cases h : y.1=0
  · simp [free,tp,ta,tt,h] at a b w
    obtain ⟨v,m⟩ := freeMissing (Odd.W false y.2.1) a.1 a.2
    rw [unused,ite_eq_left h]
    refine ⟨⟨⟨v,b,w⟩,fun x g _ => Odd.notImage m g⟩,?_⟩
    rcases a.2 with u|u <;> simp [farMark,u]
  · refine ⟨?_,fun z => h z.1⟩
    rw [unused,ite_eq_right h]
    cases e with
    | true =>
      simp [free,tp,ta,tt,h] at a b w
      exact ⟨a.1,⟨by rw [a.2];decide,b,w⟩,by rw [a.2];simp⟩
    | false =>
      simp [free,tp,ta,tt,h] at a b w
      obtain ⟨v,m⟩ := freeMissing (Odd.W true y.2.1) a.2.1 a.2.2
      exact ⟨by omega,⟨v,b,w⟩,m⟩

#print axioms free_sound
end OPAC.Core.Charges.Comp.LP
