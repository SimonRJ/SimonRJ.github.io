import Std
namespace OPAC.Cuts

/-- One row per orbit. The Booleans record membership in X at the
two consecutive residues represented by u and v. -/
structure Row where
  u : Int
  v : Int
  x : Bool
  y : Bool

def cross (r : Row) := r.x != r.y
def low (t : Int) (r : Row) := r.x && decide (r.u<t)
def high (t : Int) (r : Row) := r.y && decide (r.v≤t)
def count (f : Row → Bool) (l : List Row) : Int := (l.filter f).length
def defect (t : Int) (l : List Row) := count (low t) l - count (high t) l
def bit (x : Bool) : Int := if x then 1 else 0

theorem localBound (t : Int) (r : Row) (h : r.v≤r.u+1) :
    2*(bit (low t r) - bit (high t r)) ≤ bit (cross r) + bit r.x - bit r.y := by
  rcases r with ⟨u,v,x,y⟩
  cases x <;> cases y <;> simp [bit,low,high,cross] at * <;> omega

theorem countCons (f : Row → Bool) (l : List Row) (r : Row) :
    count f (r::l)=bit (f r)+count f l := by
  cases h : f r <;> simp [count,bit,h] <;> omega

theorem general (t : Int) (l : List Row) (h : ∀ r ∈ l, r.v≤r.u+1) :
    2*defect t l ≤ count cross l + count Row.x l - count Row.y l := by
  induction l with
  | nil => simp [defect,count]
  | cons r l ih =>
    have w := localBound t r (h _ (by simp))
    have z := ih (fun y m => h _ (List.mem_cons_of_mem r m))
    unfold defect at z ⊢
    simp only [countCons]
    omega

theorem mismatch (p t : Int) (hp : 2≤p) (l : List Row)
    (jumps : ∀ r ∈ l, r.v=r.u+1 ∨ r.v=r.u+1-p)
    (equal : count Row.x l=count Row.y l) :
    2*defect t l ≤ ((l.filter cross).length:Int) := by
  have h := general t l (by intro r m;have := jumps r m;omega)
  rw [equal,Int.add_sub_cancel] at h
  exact h

theorem eight (l : List Row) (jumps : ∀ r ∈ l, r.v=r.u+1 ∨ r.v=r.u+1-5)
    (equal : count Row.x l=count Row.y l) (cut : defect 0 l=4) :
    8 ≤ (l.filter cross).length := by
  have := mismatch 5 0 (by decide) l jumps equal
  omega

/-- The five membership flags are read in cyclic order, starting at u. -/
structure Five where
  row : Row
  b : Bool
  c : Bool
  d : Bool

def arrows (z : Five) : Int :=
  bit (cross z.row) + bit (z.row.y != z.b) + bit (z.b != z.c) +
  bit (z.c != z.d) + bit (z.d != z.row.x)

theorem localArrows (z : Five) : 2*bit (cross z.row) ≤ arrows z := by
  rcases z with ⟨⟨u,v,x,y⟩,b,c,d⟩
  cases x <;> cases y <;> cases b <;> cases c <;> cases d <;> simp [bit,cross,arrows]

theorem arrowBound (l : List Five) :
    2*count cross (l.map Five.row) ≤ (l.map arrows).sum := by
  induction l with
  | nil => simp [count]
  | cons z l ih =>
    have := localArrows z
    simp only [List.map_cons,countCons,List.sum_cons]
    omega

theorem sixteen (l : List Five)
    (jumps : ∀ r ∈ l.map Five.row, r.v=r.u+1 ∨ r.v=r.u+1-5)
    (equal : count Row.x (l.map Five.row)=count Row.y (l.map Five.row))
    (cut : defect 0 (l.map Five.row)=4) :
    16 ≤ (l.map arrows).sum := by
  have h := eight _ jumps equal cut
  have g := arrowBound l
  unfold count at g
  omega

#print axioms general
#print axioms mismatch
#print axioms eight
#print axioms sixteen
end OPAC.Cuts
