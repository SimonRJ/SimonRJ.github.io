import Slots
namespace OPAC.Blocks
open OPAC.Fibre
-- The index is the position in a list of blocks, not an expanded list.
def locate : List Nat → Nat → (Nat × Nat) × Nat
| [],_ => ((0,0),0)
| m::ms,i =>
  if i<m then ((0,i),1)
  else let a := locate ms (i-m); ((a.1.1+1,a.1.2),a.2+1)
def offset : List Nat → Nat → Nat → Nat × Nat
| [],_,_ => (0,0)
| _::_,0,i => (i,1)
| m::ms,k+1,i => let a := offset ms k i; (m+a.1,a.2+1)
def valid (ms : List Nat) (k i : Nat) := i<ms[k]?.getD 0
theorem forward (ms : List Nat) (i : Nat) (h : i<ms.sum) :
    let r := locate ms i
    let t := offset ms r.1.1 r.1.2
    valid ms r.1.1 r.1.2 ∧ t.1=i ∧ r.2≤ms.length ∧ t.2≤ms.length := by
  induction ms generalizing i with
  | nil => simp at h
  | cons m ms ih =>
    by_cases a : i<m
    · simp [locate,a,valid,offset]
    · rw [List.sum_cons] at h
      have z := ih (i-m) (by omega)
      simp only [locate,ite_eq_right a,offset,List.length_cons,valid,List.getElem?_cons_succ] at *
      omega
theorem backward (ms : List Nat) (k i : Nat) (h : valid ms k i) :
    let r := offset ms k i
    r.1<ms.sum ∧ (locate ms r.1).1=(k,i) ∧ r.2≤ms.length := by
  induction ms generalizing k with
  | nil => simp [valid] at h
  | cons m ms ih =>
    cases k with
    | zero =>
      simp [valid] at h
      simp [offset,locate,h];repeat' first | split | omega
    | succ k =>
      simp only [valid,List.getElem?_cons_succ] at h
      obtain ⟨a,b,c⟩ := ih k h
      simp [offset,locate,b,Nat.not_lt.mpr (Nat.le_add_right m (offset ms k i).1),a,c]

def adjacent (s i : Nat) :=
  if i<s then i else if (i-s)%2=0 then i+1 else i-1
def relabel (n s i : Nat) :=
  if i<s then i else if (i-s)%2=0 then s+(i-s)/2 else n-1-(i-s)/2
def undo (n s j : Nat) :=
  if j<s then j else if j-s<(n-s)/2 then s+2*(j-s) else s+2*(n-1-j)+1
theorem equivalent (n s i : Nat) (hi : i<n) (par : n%2=s%2) :
    adjacent s i<n ∧ adjacent s (adjacent s i)=i ∧ (adjacent s i=i ↔ i<s) ∧
    relabel n s i<n ∧ undo n s (relabel n s i)=i ∧
    relabel n s (adjacent s i)=mateNum n s (relabel n s i) := by
  by_cases l : i<s
  · simp [adjacent,relabel,undo,mateNum,l,hi]
  by_cases v : (i-s)%2=0
  · simp only [adjacent,relabel,undo,mateNum,ite_eq_right l,ite_eq_left v];repeat' first | split | omega
  · simp only [adjacent,relabel,undo,mateNum,ite_eq_right l,ite_eq_right v];repeat' first | split | omega
theorem onto (n s i : Nat) (hi : i<n) (par : n%2=s%2) :
    undo n s i<n ∧ relabel n s (undo n s i)=i := by
  by_cases l : i<s
  · simp [undo,relabel,l,hi]
  by_cases v : i-s<(n-s)/2
  · simp only [undo,relabel,ite_eq_right l,ite_eq_left v];repeat' first | split | omega
  · simp only [undo,relabel,ite_eq_right l,ite_eq_right v];repeat' first | split | omega
#print axioms forward
#print axioms backward
#print axioms equivalent
#print axioms onto
end OPAC.Blocks
