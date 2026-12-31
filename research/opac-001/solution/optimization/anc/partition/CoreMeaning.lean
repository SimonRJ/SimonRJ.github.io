import CoreStats
namespace OPAC.Core

/-- The cell of zero-based row r and column c contributes iff c-r ≡ k mod 5. -/
def residueCount (k : Nat) : Nat → Shape → Nat
| _, [] => 0
| r, x::xs => (List.range x).countP (fun c => decide (c%5=(k+r)%5)) + residueCount k (r+1) xs

theorem rowCount (x k : Nat) :
    (List.range x).countP (fun c => decide (c%5=k%5)) = (x+4-k%5)/5 := by
  induction x with
  | zero => simp;omega
  | succ x ih =>
    rw [List.range_succ,List.countP_append, ih]
    simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq]
    split <;> omega

theorem content_spec (k r : Nat) (xs : Shape) :
    content (k+r) xs = residueCount k r xs := by
  induction xs generalizing r with
  | nil => simp [content,residueCount]
  | cons x xs ih =>
    simp only [residueCount,content,rowCount, Int.natCast_add, Nat.add_assoc, ih]

theorem period (xs : Shape) (k : Nat) : content (k+5) xs = content k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [content,content,Nat.add_mod_right,show k+5+1=k+1+5 by omega,ih]

theorem sumContent (xs : Shape) :
    content 0 xs + content 1 xs + content 2 xs + content 3 xs + content 4 xs = xs.sum := by
  induction xs with
  | nil => simp [content]
  | cons x xs ih =>
    have h : content 5 xs = content 0 xs := period xs 0
    simp [content]
    omega

/-- Integer five-core coordinates satisfy the equations of §12 and
compute the exact integer crank, before reduction modulo five. -/
theorem crank_spec (xs : Shape) (size : xs.sum % 5=4) :
    ∃ a b c d e : Int, a+b+c+d+e=1 ∧
    content 0 xs-content 1 xs = a+e ∧
    content 1 xs-content 2 xs = -a+b+e ∧
    content 2 xs-content 3 xs = -b+c ∧
    content 3 xs-content 4 xs = -c+d-e ∧
    content 4 xs-content 0 xs = -d-e ∧
    crank xs = b+2*c+3*d+4*e := by
  let e := (3*(content 0 xs-content 1 xs)+2*(content 1 xs-content 2 xs)+
    (content 2 xs-content 3 xs)-(content 4 xs-content 0 xs)-1)/5
  refine ⟨content 0 xs-content 1 xs-e, content 0 xs-content 2 xs-2*e,
    content 0 xs-content 3 xs-2*e, content 0 xs-content 4 xs-e, e, ?_⟩
  have h := sumContent xs
  dsimp [e,crank]
  omega

theorem crank_unique (xs : Shape) (a b c d e : Int)
    (hs : a+b+c+d+e=1)
    (h0 : content 0 xs-content 1 xs = a+e)
    (h1 : content 1 xs-content 2 xs = -a+b+e)
    (h2 : content 2 xs-content 3 xs = -b+c)
    (h4 : content 4 xs-content 0 xs = -d-e) :
    crank xs = b+2*c+3*d+4*e := by
  dsimp [crank]
  omega

def color (r c : Nat) : Int := if (r+c)%2=0 then 1 else -1

def board : Nat → Shape → Int
| _, [] => 0
| r, x::xs => ((List.range x).map (color r)).sum + board (r+1) xs

theorem rowColor (r x : Nat) :
    ((List.range x).map (color r)).sum =
      if r%2=0 then ((x%2:Nat):Int) else -((x%2:Nat):Int) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,color]
    split <;> split <;> omega

theorem board_eq (r : Nat) (xs : Shape) : board r xs = if r%2=0 then bg xs else -bg xs := by
  induction xs generalizing r with
  | nil => simp [board,bg]
  | cons x xs ih =>
    rw [board,rowColor,ih,bg]
    split <;> split <;> omega

theorem bg_spec (xs : Shape) : bg xs = board 0 xs := by simp [board_eq]

#print axioms crank_spec
#print axioms content_spec
#print axioms bg_spec
end OPAC.Core
