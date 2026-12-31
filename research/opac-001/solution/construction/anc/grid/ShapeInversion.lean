import GridCycle
import GridInversion

namespace OPAC.Grid

variable {p n d : Nat} {u v : Word}

private def unpackRows (b : Nat) (w : Word) := decode b w.reverse
private theorem lessWidth (b : Nat) (w : Word) :
    unpackRows b (false::w)=unpackRows (b-1) w := by
  unfold unpackRows decode
  rw [List.reverse_reverse,List.reverse_reverse]
  rfl
private theorem useRow (b : Nat) (w : Word) :
    unpackRows b (true::w)=b::unpackRows b w := by
  unfold unpackRows decode
  rw [List.reverse_reverse,List.reverse_reverse]
  rfl
private theorem rowBound (b : Nat) (w : Word) : width (unpackRows b w)≤b := by
  induction w generalizing b with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    cases i
    · rw [lessWidth];exact Nat.le_trans (ih _) (Nat.sub_le _ _)
    · rw [useRow];exact Nat.le_refl _

private theorem rowOrder {b : Nat} (h : List.Lex (· < ·) u v) (len : u.length=v.length)
    (q : IsPart (unpackRows b v)) : unpackRows b u < unpackRows b v := by
  induction h generalizing b with
  | nil => simp at len
  | @cons i u v w ih =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    cases i
    · rw [lessWidth] at q
      rw [lessWidth,lessWidth];exact ih len q
    · rw [useRow] at q
      rw [useRow,useRow]
      exact List.cons_lt_cons_self.mpr (ih len (OPAC.cap q.2.2).1)
  | @rel i u j v w =>
    have e : i=false ∧ j=true := by cases i <;> cases j <;> first | contradiction | decide
    obtain ⟨rfl,rfl⟩ := e
    rw [useRow] at q
    have p : 0<b := q.1
    rw [lessWidth,useRow]
    have H := rowBound (b-1) u
    cases z : unpackRows (b-1) u with
    | nil => exact List.lex_lt.mp List.Lex.nil
    | cons a y =>
      rw [z] at H
      change a≤b-1 at H
      exact List.lex_lt.mp (List.Lex.rel (by omega : a<b))

theorem decodeOrder (h : u.reverse<v.reverse) (l : u.length=v.length)
    (q : IsPart (decode n v)) : decode n u<decode n v := by
  have w : IsPart (unpackRows n v.reverse) := by simpa [unpackRows] using q
  have e := rowOrder (List.lex_lt.mpr h) (by simp [l]) w
  simpa [unpackRows] using e

private theorem zeroStep (h : p=5 ∨ p=7) (l : u.length=2*n+1) (m : cap p n 0 u=1) :
    forward p n (decode n u)=decode n (send (cap p n 0) (cap p n 1) (2*n+1) u) := by
  obtain ⟨_,_,r,f⟩ := dec h l m
  have t : rankMod p (decode n u)=0 := by simp [rankMod,r]
  rw [forward,jump]
  dsimp only
  rw [t,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1<p),pull,ite_eq_left rfl,push,
    ite_eq_right (by decide : ¬(1:Nat)=0),ite_eq_left (by omega : 2*1<p)]
  change transport p n 0 1 (decode n u)=_
  rw [transport,tableEq h,tableEq h,f]

theorem actualInversion (h : p=5 ∨ p=7) (c : EqualTotals p n) (m : 2≤cap p n 0 []) :
    ∃ x y : Shape, validInput p n 0 x ∧ validInput p n 0 y ∧ x<y ∧
      forward p n y<forward p n x := by
  have a := tree p n 0
  have b := tree p n 1
  obtain ⟨u,v,L,R,A,B,s,t⟩ := inversion a b (c 0 1) m
  obtain ⟨x,y,z,_⟩ := dec h L A
  obtain ⟨X,Y,Z,_⟩ := dec h R B
  refine ⟨_,_,⟨x,y,z⟩,⟨X,Y,Z⟩,decodeOrder s (L.trans R.symm) X,?_⟩
  rw [zeroStep h R B,zeroStep h L A]
  obtain ⟨U,F,_⟩ := imageLaw a b (c 0 1) L A
  obtain ⟨V,_,_⟩ := imageLaw a b (c 0 1) R B
  exact decodeOrder t (V.trans U.symm) (dec h U F).1

private theorem parentBound {a : Weight} (x : Tree d a) (l : u.length≤d) :
    a u≤a [] := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons i u ih =>
    simp only [List.length_cons] at l
    have := x.split u (by omega)
    specialize ih (by omega)
    cases i <;> omega

private theorem twoPaths {a : Weight} (x : Tree d a) (l : u.length≤d) (r : v.length=u.length)
    (f : 0<a u) (g : 0<a v) (n : u≠v) : 2≤a [] := by
  induction u generalizing v with
  | nil => exact False.elim (n (List.eq_nil_of_length_eq_zero r).symm)
  | cons i u ih =>
    cases v with
    | nil => simp at r
    | cons j v =>
      simp only [List.length_cons,Nat.succ.injEq] at l r
      have s := x.split u (by omega)
      have t := x.split v (by omega)
      by_cases e : u=v
      · subst v
        have w := parentBound x (u:=u) (by omega)
        cases i <;> cases j <;> first | exact False.elim (n rfl) | omega
      · exact ih (by omega) r (by cases i <;> omega) (by cases j <;> omega) e

private theorem onesValid (a k : Nat) (l : 1≤a) : Valid a (List.replicate k 1) := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    exact ⟨by decide,l,ih 1 (Nat.le_refl _)⟩

-- At n=2b+c−2, put all c−1 extra cells in row two, or put one in
-- row three. Both shapes have b rows and width b.
theorem zeroPair (h : 9≤n) :
    ∃ x y : Shape, x≠y ∧ IsPart x ∧ x.sum=n ∧ rank x=0 ∧
      IsPart y ∧ y.sum=n ∧ rank y=0 := by
  let b := (n-1)/2
  let c := n-2*b+2
  have B : 4≤b := by unfold b;omega
  have C : 3≤c ∧ c≤4 := by unfold c b;omega
  let x := b::c::List.replicate (b-2) 1
  let y := b::(c-1)::2::List.replicate (b-3) 1
  have X : IsPart x :=
    ⟨by omega,Nat.le_refl _,by omega,by omega,onesValid _ _ (by omega)⟩
  have Y : IsPart y :=
    ⟨by omega,Nat.le_refl _,by omega,by omega,by decide,by omega,onesValid _ _ (by decide)⟩
  have A : n=2*b+c-2 := by unfold c;omega
  refine ⟨x,y,?_,X,?_,?_,Y,?_,?_⟩
  all_goals simp [x,y,List.sum_replicate_nat,rank] <;> omega

theorem zeroCapacity (h : p=5 ∨ p=7) (l : 9≤n) : 2≤cap p n 0 [] := by
  obtain ⟨x,y,N,X,L,R,Y,U,V⟩ := zeroPair l
  obtain ⟨a,b,c⟩ := enc h X L (r:=0) (by rw [R])
  obtain ⟨f,g,j⟩ := enc h Y U (r:=0) (by rw [V])
  have w : encode n x≠encode n y := by
    intro e
    exact N (c.symm.trans ((congrArg (decode n) e).trans j))
  exact twoPaths (tree p n 0) (Nat.le_of_eq a) (f.trans a.symm) (by omega) (by omega) w

theorem inversionBeyondFirst (h : p=5 ∨ p=7) (c : EqualTotals p n) (l : 9≤n) :
    ∃ x y : Shape, validInput p n 0 x ∧ validInput p n 0 y ∧ x<y ∧
      forward p n y<forward p n x :=
  actualInversion h c (zeroCapacity h l)

#print axioms decodeOrder
#print axioms actualInversion
#print axioms zeroCapacity
#print axioms inversionBeyondFirst
end OPAC.Grid
