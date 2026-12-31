import Boundary
namespace OPAC.Grid
variable {a b : Weight} {u v : Word} {d : Nat}

def col (a b : Weight) (v : Word) : Word → List Nat
| [] => [cross a b [] v]
| i::w => cross a b (i::w) v :: col a b v w

theorem top (a b : Weight) (v u : Word) : (col a b v u).headD 0=cross a b u v := by
  cases u <;> rfl

theorem initCol (a b : Weight) (u : Word) : start a u=col a b [] u := by
  induction u <;> simp_all [start,col,baseEdge]

theorem shiftCol (a b : Weight) (u v : Word) (j : Bool) :
    extend j (b (j::v)) u (col a b v u)=col a b (j::v) u := by
  induction u with
  | nil => simp only [col,extend];rw [cross]
  | cons i w ih =>
    have H (m : Nat) : extend j (b (j::v)) (i::w) (m::col a b v w)=
        corner (i==j) (cross a b w v) m ((extend j (b (j::v)) w (col a b v w)).headD 0)::
        extend j (b (j::v)) w (col a b v w) := by cases w <;> rfl
    simp only [col,H,ih,top,fork]

theorem findLeaf (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length=d) (f : Nat) (r : v.length+f=d) (w : cross a b u v=1) :
    let z:=buildWord b u f v (col a b v u)
    z.length=d ∧ cross a b u z=1 := by
  induction f generalizing v with
  | zero => exact ⟨by simpa [buildWord] using r,w⟩
  | succ f ih =>
    have s := (sums x y e u v (by omega) (by omega)).2 (by omega)
    dsimp only
    rw [buildWord,shiftCol];dsimp only;rw [top]
    split <;> rename_i j
    · exact ih (by simp;omega) j
    · rw [shiftCol];exact ih (by simp;omega) (by omega)

theorem unique (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length=d) (z : a u=1) {w : Word}
    (r : v.length≤d) (bnd : w.length=v.length)
    (s : cross a b u v=1) (t : cross a b u w=1) : v=w := by
  induction v generalizing w with
  | nil => exact (List.eq_nil_of_length_eq_zero bnd).symm
  | cons j v ih =>
    cases w with
    | nil => simp at bnd
    | cons i w =>
      simp only [List.length_cons] at bnd r
      have step {c : Word} (g : c.length<d) (v : Bool) (o : cross a b u (v::c)=1) :
          cross a b u c=1 := by
        have K := rowCap x y e (u:=u) (v:=c) (by omega) (by omega)
        have S := (sums x y e u c (by omega) (by omega)).2 g
        cases v <;> omega
      have m := step (by omega) j s
      have n := step (by omega) i t
      have W := ih (by omega) (by omega : w.length=v.length) m n
      subst w
      have S := (sums x y e u v (by omega) (by omega)).2 (by omega)
      cases i <;> cases j <;> first | rfl | omega

theorem imageLaw (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length=d) (w : a u=1) :
    let v := send a b d u
    v.length=d ∧ b v=1 ∧ cross a b u v=1 := by
  have t := findLeaf x y e l d (v:=[]) (Nat.zero_add _) ((baseEdge a b u).trans w)
  unfold send;rw [initCol]
  let v := buildWord b u d [] (col a b [] u)
  have V : v.length=d := t.1
  have C : cross a b u v=1 := t.2
  have A := colCap x y e (u:=u) (v:=v) (by omega) (by omega)
  have B := y.small v V
  exact ⟨V,by change b v=1;omega,C⟩

theorem reversible (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length=d) (w : a u=1) :
    let v := send a b d u
    v.length=d ∧ b v=1 ∧ send b a d v=u := by
  obtain ⟨V,B,C⟩ := imageLaw x y e l w
  obtain ⟨L,_,A⟩ := imageLaw y x e.symm V B
  exact ⟨V,B,unique y x e.symm V B (by omega) (by omega) A ((transpose e _ _).symm.trans C)⟩
#print axioms imageLaw
#print axioms reversible
end OPAC.Grid
