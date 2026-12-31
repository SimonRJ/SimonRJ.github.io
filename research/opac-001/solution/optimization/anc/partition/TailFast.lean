import TailPacked

/-! Portable exact comparison using the two coefficient packs. -/
namespace OPAC.Tail.Packed

def check (n t : Nat) : Bool :=
  let d := digit (2^453) (allP (2^453) 453 453)
  let e := digit (2^902) (allS (2^902) 902 451)
  decide (d t + d (t-2) > 2*d (t-1)+e n)

theorem checked {n t : Nat} (hn : n<902) (ht : t<453) (h : check n t=true) :
    g t>s n := by
  have d (i : Nat) (u : i<453) := allPRead 453 i u
  have e : digit (2^902) (allS (2^902) 902 451) n=s n := allSRead 902 n hn
  unfold check at h
  dsimp only at h
  rw [d t ht,d (t-2) (by omega),d (t-1) (by omega),e] at h
  have := of_decide_eq_true h
  unfold g;omega

#print axioms checked
end OPAC.Tail.Packed
