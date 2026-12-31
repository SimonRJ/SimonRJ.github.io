import Reserve
import Board
namespace OPAC.Engine
open OPAC.Fibre OPAC.Variation.Perm
def window (h : Nat) (z : Int) (w : Int) :=
  if -(h:Int)≤w ∧ w≤h then z else 0

theorem delta (h : Nat) (z w : Int) :
    OPAC.Fibre.total (List.range (2*h+1)) (fun j => if w=shift h 1 j then z else 0)=window h z w := by
  by_cases e : -(h:Int)≤w ∧ w≤h
  · have u : (w+h).toNat∈List.range (2*h+1) := List.mem_range.mpr (by omega)
    rw [onePoint List.nodup_range u,window,ite_eq_left e]
    · simp [shift];omega
    · intro i _ f;simp [shift];omega
  · have k (j : Nat) (v : j∈List.range (2*h+1)) : w≠shift h 1 j := by
      simp [shift,List.mem_range] at *;omega
    rw [byTerms _ (g:=fun _ => 0) (by intro j v;rw [ite_eq_right (k j v)])]
    simp [totalConst,window,e]

theorem expanded (h N : Nat) (C : Int → Int) (f : limit C N) (w : Int) :
    OPAC.Fibre.total (span N) (fun i => window h (C i) (w-i))=expand h 1 C w := by
  simp only [←delta]
  rw [totalSwap]
  apply byTerms
  intro j _
  by_cases e : w-shift h 1 j∈span N
  · rw [onePoint (ndSpan _) e]
    · simp;omega
    · intro i _ t;split <;> omega
  · rw [spanMem] at e
    rw [f _ (by omega)]
    rw [byTerms _ (g:=fun _ => 0) (by
      intro i t;rw [spanMem] at t;split <;> omega)]
    simp [totalConst]

theorem piece (h : Nat) (hp : 0<h) (w : Nat) (b : Block) :
    (allAt h w b:Int)=if b.bent then
      window h b.count (w-b.i+1)-window h b.count (w-b.i)+window h b.count (w-b.i-1)
      else window h b.count (w-b.i) := by
  have e : atWeight h b w=w ↔ includes h b w := by
    constructor
    · intro a;rw [←a];exact hits _ _ _
    · exact unchanged h hp b w
  cases k : b.bent <;> simp [allAt,e,includes,k,window] <;> (repeat' split) <;> omega

theorem conv (B : Int → Int) (s : Int) (h : Nat) (w : Int) :
    expand h 1 (rest B s) w+
      (expand h 1 (defect B s) (w+1)-expand h 1 (defect B s) w+expand h 1 (defect B s) (w-1))=
      expand h 1 B w := by
  unfold expand
  rw [←totalSub,←totalAdd,←totalAdd]
  apply byTerms
  intro i _
  rw [rest,show w+1-shift h 1 i=w-shift h 1 i+1 by omega,
    show w-1-shift h 1 i=w-shift h 1 i-1 by omega];omega
#print axioms piece
end OPAC.Engine
