import CoreMissing
namespace OPAC.Core.Charges.Odd
open List

theorem zeroRoute {w : Int} {s : Shape} (n : 1∉s)
    (h : ∀ z t, IsPart t → 1∉t → borrow z t≠(w,s)) : missing 0 w s :=
  noRoute (by decide) n h

theorem repeated {x : Nat} {l : Shape} (a : 3≤x) (n : 1∉l) (w : Int) :
    missing 0 w (x::x::l) := by
  apply zeroRoute (by simp [n];omega)
  intro z t v m e
  cases t with
  | nil =>
    have q : x∈(borrow z []).2 := by rw [e];simp
    simp [borrow] at q;omega
  | cons y t =>
    simp only [borrow,Prod.mk.injEq,List.cons.injEq] at e
    have b := v.2.2
    rw [e.2.2] at b
    have := b.2.1
    omega

theorem pure {w : Int} {k : Nat} (u : k≠indexW w+2) (v : k+indexW w≠1) :
    missing 0 w (List.replicate k 2) := by
  apply zeroRoute (by simp)
  intro z t g n e
  cases t with
  | nil =>
    simp only [borrow,Prod.mk.injEq] at e
    have l := congrArg List.length e.2
    simp only [List.length_replicate] at l
    rw [←e.1] at u v
    unfold indexW shiftW at *
    (repeat' split at u) <;> (repeat' split at v) <;> (repeat' split at l) <;> omega
  | cons x t =>
    have q : x+1∈(w,List.replicate k 2).2 := by rw [←e];simp [borrow]
    change x+1∈List.replicate k 2 at q
    have b := g.1
    simp at q n;omega

def ascend (w : Int) := if -1≤w ∧ w≤2 then if w≤0 then w-2 else w+2 else shiftW w
def fuel (w : Int) (k : Nat) := if -1≤w ∧ w≤2 then 1 else indexW w+2+k

theorem short_bad {w : Int} {k : Nat} (l : k≤1) (h : missing 0 w (List.replicate k 2)) :
    (w=0 ∨ w=1 → k=0) ∧ (w= -1 ∨ w=2 → k=1) := by
  constructor
  · intro e
    by_cases a : k=0
    · exact a
    have b : k=1 := by omega
    subst k
    rcases e with rfl|rfl
    · exact False.elim (noBorrow h (z:=2) (t:=[]) trivial (by simp) rfl)
    · exact False.elim (noBorrow h (z:=-1) (t:=[]) trivial (by simp) rfl)
  · intro e
    by_cases a : k=1
    · exact a
    have b : k=0 := by omega
    subst k
    rcases e with rfl|rfl
    · exact False.elim (noBorrow h (z:=1) (t:=[]) trivial (by simp) rfl)
    · exact False.elim (noBorrow h (z:=0) (t:=[]) trivial (by simp) rfl)

theorem ascend_spec {w : Int} {k : Nat} (l : k≤1) (h : missing 0 w (List.replicate k 2)) :
    missing 0 (ascend w) (List.replicate (fuel w k) 2) ∧ ascend w%2=w%2 ∧
    residualW (ascend w)+4*fuel w k=residualW w+4*k+10 := by
  have a := short_bad l h
  refine ⟨pure ?_ ?_,?_,?_⟩
  · unfold fuel indexW ascend shiftW
    (repeat' split) <;> omega
  · unfold fuel indexW ascend shiftW;(repeat' split) <;> omega
  · unfold ascend shiftW;(repeat' split) <;> omega
  · unfold ascend shiftW fuel indexW residualW
    split
    · have q : w= -1 ∨ w=0 ∨ w=1 ∨ w=2 := by omega
      rcases q with rfl|rfl|rfl|rfl <;> simp <;> omega
    · split
      all_goals rw [Int.natCast_add,Int.natCast_add,Int.toNat_of_nonneg (by omega)];grind

theorem ascend_inj {w z : Int} {k i : Nat} (e : ascend w=ascend z) (f : fuel w k=fuel z i) :
    w=z := by
  unfold fuel at f
  unfold ascend shiftW at e
  (repeat' split at e) <;> (repeat' split at f) <;> omega

#print axioms ascend_spec
end OPAC.Core.Charges.Odd
