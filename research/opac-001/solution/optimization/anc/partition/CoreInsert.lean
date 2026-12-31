import CoreEven
namespace OPAC.Core.Charges
open List

def put (a : Nat) : Shape → Shape
| [] => [a]
| x::l => if x≤a then a::x::l else x::put a l

theorem put_valid {s : Shape} {a b : Nat} (p : 0<a) (h : Valid b s) (k : a≤b) :
    Valid b (put a s) := by
  induction s generalizing b with
  | nil => exact ⟨p,k,True.intro⟩
  | cons x l ih =>
    obtain ⟨g,u,v⟩ := h
    rw [put]
    split
    · exact ⟨p,k,g,by assumption,v⟩
    · exact ⟨g,u,ih v (by omega)⟩

theorem put_part {s : Shape} {a : Nat} (p : 0<a) (h : IsPart s) : IsPart (put a s) :=
  (cap (put_valid p (mono h (by omega : width s≤width s+a)) (by omega))).1

theorem put_mem (s : Shape) (a x : Nat) : x∈put a s ↔ x=a ∨ x∈s := by
  induction s with
  | nil => simp [put]
  | cons y s ih =>
    rw [put];split <;> simp [ih] <;> grind

theorem put_sum (s : Shape) (a : Nat) : (put a s).sum=s.sum+a := by
  induction s with
  | nil => simp [put]
  | cons y s ih => rw [put];split <;> simp [ih] <;> omega

theorem erase_put (s : Shape) (a : Nat) : (put a s).erase a=s := by
  induction s with
  | nil => simp [put]
  | cons y s ih =>
    rw [put];split
    · simp
    · rw [List.erase_cons_tail (by simp;omega),ih]

theorem erase_valid {b : Nat} {s : Shape} (v : Valid b s) (a : Nat) :
    Valid b (s.erase a) := by
  induction s generalizing b with
  | nil => exact True.intro
  | cons x s ih =>
    obtain ⟨p,u,h⟩ := v
    by_cases e : x=a
    · rw [e,List.erase_cons_head]
      exact mono h u
    · rw [List.erase_cons_tail (by simp [e])]
      exact ⟨p,u,ih h⟩

theorem valid_le {l : Shape} {a b : Nat} (v : Valid b l) (m : a∈l) : a≤b := by
  induction l generalizing b with
  | nil => simp at m
  | cons x l ih =>
    obtain ⟨_,q,r⟩ := v
    exact (List.mem_cons.mp m).elim (fun e => e.symm ▸ q) (fun h => Nat.le_trans (ih r h) q)

theorem put_erase {s : Shape} {b a : Nat} (v : Valid b s) (m : a∈s) :
    put a (s.erase a)=s := by
  induction s generalizing b with
  | nil => simp at m
  | cons x s ih =>
    obtain ⟨p,u,h⟩ := v
    by_cases e : x=a
    · subst x
      rw [List.erase_cons_head]
      cases s with
      | nil => rfl
      | cons y l => rw [put,ite_eq_left h.2.1]
    · have t := (List.mem_cons.mp m).resolve_left (Ne.symm e)
      have z := valid_le h t
      rw [List.erase_cons_tail (by simp [e]),put,ite_eq_right (by omega),ih h t]

def injectPart (p : Nat) (t : Term) : Term := (t.1,put p t.2)
theorem injectPart_inj (p : Nat) (x y : Term) (e : injectPart p x=injectPart p y) : x=y := by
  have q := congrArg (fun t : Term => t.2.erase p) e
  simp only [injectPart,erase_put] at q
  exact Prod.ext (have w := congrArg Prod.fst e;w) q

end OPAC.Core.Charges
