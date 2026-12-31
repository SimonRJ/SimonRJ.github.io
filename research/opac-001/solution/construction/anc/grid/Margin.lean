import Diamond
namespace OPAC.Grid
abbrev Word := List Bool
abbrev Weight := Word → Nat

-- Words are stored in reverse so that extending a boundary is cons.
structure Tree (d : Nat) (a : Weight) : Prop where
  split : ∀ u : Word, u.length<d → a (false::u)+a (true::u)=a u
  small : ∀ u : Word, u.length=d → a u≤1

def cross (a b : Weight) : Word → Word → Nat
| [],[] => a []
| [],j::v => b (j::v)
| i::u,[] => a (i::u)
| i::u,j::v => corner (i==j) (cross a b u v) (cross a b (i::u) v) (cross a b u (j::v))
termination_by u v => u.length+v.length
decreasing_by all_goals simp <;> omega

variable {a b : Weight} {u v : Word} {d : Nat}
theorem leftEdge (e : a []=b []) (v : Word) : cross a b [] v=b v := by
  cases v <;> rw [cross];exact e
theorem baseEdge (a b : Weight) (u : Word) : cross a b u []=a u := by
  cases u <;> rw [cross]
theorem fork (a b : Weight) (i j : Bool) (u v : Word) :
    cross a b (i::u) (j::v)=corner (i==j) (cross a b u v) (cross a b (i::u) v) (cross a b u (j::v)) := by
  rw [cross]
theorem transpose (e : a []=b []) (u v : Word) : cross a b u v=cross b a v u := by
  match u,v with
  | [],v => rw [leftEdge e,baseEdge]
  | i::u,[] => rw [baseEdge,leftEdge e.symm]
  | i::u,j::v =>
    rw [fork,fork,transpose e u v,transpose e (i::u) v,transpose e u (j::v),
      sym,show (i==j)=(j==i) by cases i <;> cases j <;> decide]
termination_by u.length+v.length
decreasing_by all_goals simp <;> omega

theorem sums (x : Tree d a) (y : Tree d b) (e : a []=b []) (u v : Word)
    (l : u.length≤d) (r : v.length≤d) :
    (u.length<d → cross a b (false::u) v+cross a b (true::u) v=cross a b u v) ∧
    (v.length<d → cross a b u (false::v)+cross a b u (true::v)=cross a b u v) := by
  constructor
  · intro h
    cases v with
    | nil => simp only [baseEdge];exact x.split _ h
    | cons j v =>
      have L := (sums x y e u v l (by simp at r;omega)).1 h
      have R := (sums x y e u v l (by simp at r;omega)).2 (by simp at r;omega)
      have T : cross a b u (j::v)≤cross a b u v := by cases j <;> omega
      rw [fork,fork,sym (false==j),sym (true==j)]
      rw [show (true==j)=(!(false==j)) by cases j <;> decide]
      exact marginal _ T L
  · intro h
    cases u with
    | nil => simp only [leftEdge e];exact y.split _ h
    | cons i u =>
      have L := (sums x y e u v (by simp at l;omega) r).1 (by simp at l;omega)
      have R := (sums x y e u v (by simp at l;omega) r).2 h
      have T : cross a b (i::u) v≤cross a b u v := by cases i <;> omega
      rw [fork,fork,show (i==true)=(!(i==false)) by cases i <;> decide]
      exact marginal _ T R
termination_by u.length+v.length
decreasing_by all_goals simp_all <;> omega
theorem rowCap (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length≤d) (r : v.length≤d) : cross a b u v≤a u := by
  induction v with
  | nil => rw [baseEdge];exact Nat.le_refl _
  | cons j v ih =>
    simp at r
    have := sums x y e u v l (by omega)
    have z := this.2 (by omega)
    specialize ih (by omega)
    cases j <;> omega
theorem colCap (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length≤d) (r : v.length≤d) : cross a b u v≤b v := by
  rw [transpose e];exact rowCap y x e.symm r l

#print axioms transpose
#print axioms sums
end OPAC.Grid
