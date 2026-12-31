import Hybrid
namespace Strip.Examples
open OPAC OPAC.Port OPAC.Port.Direct
def single (n p : Nat) (x y : Shape) :=
  x∈parts n ∧ (parts n).filter (fun z => rankMod p z == (rankMod p x + 1)%p)=[y]
instance (n p : Nat) (x y : Shape) : Decidable (single n p x y) := by unfold single;infer_instance
theorem forced {n p : Nat} {f : Shape → Shape} (h : Statement p n f)
    (x y : Shape) (w : single n p x y) : f x=y := by
  have a := h x w.1
  have g : rankMod p (f x)=(rankMod p x+1)%p := a.2.1 1
  have z : f x∈(parts n).filter (fun z => rankMod p z == (rankMod p x+1)%p) := List.mem_filter.mpr ⟨a.1,by simp [g]⟩
  rw [w.2] at z;simpa using z

theorem seven (f : Shape → Shape) (h : Statement 7 5 f) :
    [[3,1,1],[3,2],[4,1],[1,1,1,1,1],[5],[2,1,1,1],[2,2,1]].map f =
    [[3,2],[4,1],[1,1,1,1,1],[5],[2,1,1,1],[2,2,1],[3,1,1]] := by
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  repeat' first | constructor | apply forced h _ _ (by decide +kernel)

theorem five (f : Shape → Shape) (h : Statement 5 4 f) :
    [[2,2],[3,1],[1,1,1,1],[4],[2,1,1]].map f =
    [[3,1],[1,1,1,1],[4],[2,1,1],[2,2]] := by
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  repeat' first | constructor | apply forced h _ _ (by decide +kernel)

theorem hook :
    Hybrid.step (s:=false) (n:=9) (by simp [good]) [5,1,1,1,1]=[3,1,1,1,1,1,1] := by
  have w : fits 2 9 4 2 := by unfold fits valid side;decide
  have a : active 2 9 4 := ⟨2,w⟩
  have e : Hybrid.T.code [5,1,1,1,1]=[(9,4)] :=
    Hybrid.T.enc (d:=[(9,4)]) (by unfold shape;exact ⟨by decide,trivial⟩)
  have u : Hybrid.T.U false [5,1,1,1,1] := by
    rw [Hybrid.T.U,e];exact Or.inl a
  rw [Hybrid.fastStep (n:=9) (by simp [good]) u,Hybrid.T.S,e,move,show Hybrid.T.half false=2 by rfl,
    ite_eq_left a,nextAt (Or.inl rfl) w]
  rfl
#print axioms seven
#print axioms five
#print axioms hook
end Strip.Examples
