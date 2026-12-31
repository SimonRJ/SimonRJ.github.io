import RoundRate
namespace OPAC.Strip
def side (x : Bool × Nat) : Int := if x.1 then 1 else 0
def swapNet (d : Nat) : Net (fun x : Bool × Nat => x.2 < d) side d where
  run z := ((!z.1.1,z.2),z.1.2)
  spec := by
    rintro ⟨⟨b,j⟩,i⟩ ⟨v,w⟩
    cases b <;> exact ⟨⟨w,v⟩,rfl,by simp [side]⟩

theorem firstPort (d : Nat) (x : Bool × Nat) : port (swapNet d) x=0 := by
  unfold port
  split
  · rfl
  cases d with
  | zero => rfl
  | succ n =>
    rw [List.range_succ_eq_map]
    cases x with
    | mk b j =>
      cases j with
      | zero => rfl
      | succ k =>
        have u : (List.find? (fun i => ((swapNet (n+1)).run ((b,k+1),i)).2 == 0)
            (0::(List.range n).map Nat.succ))=none := by
          apply List.find?_eq_none.mpr
          intro i _
          simp [swapNet]
        rw [u];rfl

theorem sharpRound (d j : Nat) : hit (swapNet d) (false,j) ↔ j=0 := by
  unfold hit
  rw [firstPort,firstPort]
  rfl
#print axioms sharpRound
end OPAC.Strip
