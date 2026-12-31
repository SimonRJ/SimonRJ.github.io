import CrossLaws

namespace OPAC.Grid

variable {a b : Weight} {d : Nat} {u v : Word}

-- The whole support still lies below u, and the next bit splits it.
def FirstFork (d : Nat) (a : Weight) (u : Word) :=
  u.length<d ∧ a u=a [] ∧ 0<a (false::u) ∧ 0<a (true::u)

theorem firstFork (x : Tree d a) (m : 2≤a []) :
    ∃ u : Word, FirstFork d a u := by
  suffices h : ∀ n (w : Word), w.length+n=d → a w=a [] → ∃ u, FirstFork d a u from
    h d [] (Nat.zero_add d) rfl
  intro n
  induction n with
  | zero =>
    intro w l r
    have := x.small w (by omega)
    omega
  | succ n ih =>
    intro w l r
    have s := x.split w (by omega)
    by_cases f : a (false::w)=0
    · exact ih (true::w) (by simp;omega) (by omega)
    by_cases t : a (true::w)=0
    · exact ih (false::w) (by simp;omega) (by omega)
    exact ⟨w,by omega,r,by omega,by omega⟩

theorem crossLower (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length≤d) (r : v.length≤d) :
    a u + b v ≤ a [] + cross a b u v := by
  induction u with
  | nil => rw [leftEdge e];exact Nat.le_refl _
  | cons i u ih =>
    simp only [List.length_cons] at l
    have h := ih (by omega)
    have w := x.split u (by omega)
    have s := (sums x y e u v (by omega) r).1 (by omega)
    have c := rowCap x y e (u:=false::u) (by simpa using l) r
    have t := rowCap x y e (u:=true::u) (by simpa using l) r
    cases i <;> omega

private theorem positiveCorner {m i j : Nat} (a : 0<m) (b : 0<i) (c : 0<j) :
    0<corner false m i j := by
  have := Nat.mul_pos b c
  exact Nat.div_pos (by omega : m≤i*j+m-1) a

theorem offDiagonal (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (f : FirstFork d a u) (g : FirstFork d b v) :
    0<cross a b (false::u) (true::v) ∧ 0<cross a b (true::u) (false::v) := by
  obtain ⟨l,p,c,t⟩ := f
  obtain ⟨r,q,h,k⟩ := g
  have m := crossLower x y e (u:=u) (v:=v) (by omega) (by omega)
  have s := x.split u l
  have w : 0<cross a b u v := by omega
  have A (i : Bool) : 0<cross a b (i::u) v := by
    have := crossLower x y e (u:=i::u) (v:=v) (by simp;omega) (by omega)
    cases i <;> omega
  have B (j : Bool) : 0<cross a b u (j::v) := by
    have := crossLower x y e (u:=u) (v:=j::v) (by omega) (by simp;omega)
    cases j <;> omega
  rw [fork,fork]
  exact ⟨positiveCorner w (A false) (B true),positiveCorner w (A true) (B false)⟩

private theorem extendRow (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (n : Nat) (l : u.length+n=d) (r : v.length≤d) (p : 0<cross a b u v) :
    ∃ w : Word, (w++u).length=d ∧ 0<cross a b (w++u) v := by
  induction n generalizing u with
  | zero => exact ⟨[],l,p⟩
  | succ n ih =>
    have s := (sums x y e u v (by omega) r).1 (by omega)
    obtain ⟨i,h⟩ : ∃ i, 0<cross a b (i::u) v := by
      by_cases g : 0<cross a b (false::u) v
      · exact ⟨false,g⟩
      · exact ⟨true,by omega⟩
    obtain ⟨w,b,c⟩ := ih (u:=i::u) (by simp;omega) h
    refine ⟨w++[i],?_⟩
    rw [List.append_assoc,List.singleton_append]
    exact ⟨b,c⟩

-- Every positive intersection contains a pair of leaves actually matched by send.
theorem matchedBelow (x : Tree d a) (y : Tree d b) (e : a []=b [])
    (l : u.length≤d) (r : v.length≤d) (p : 0<cross a b u v) :
    ∃ w z : Word, (w++u).length=d ∧ a (w++u)=1 ∧
      (z++v).length=d ∧ b (z++v)=1 ∧ send a b d (w++u)=z++v := by
  obtain ⟨w,L,A⟩ := extendRow x y e (d-u.length) (by omega) r p
  rw [transpose e] at A
  obtain ⟨z,R,B⟩ := extendRow y x e.symm (d-v.length) (by omega) (by omega) A
  rw [transpose e.symm] at B
  have i := rowCap x y e (u:=w++u) (v:=z++v) (by omega) (by omega)
  have j := colCap x y e (u:=w++u) (v:=z++v) (by omega) (by omega)
  have c := x.small _ L
  have t := y.small _ R
  have f : a (w++u)=1 := by omega
  obtain ⟨m,_,h⟩ := imageLaw x y e L f
  exact ⟨w,z,L,f,R,by omega,unique x y e L f (by omega) (by omega) h (by omega)⟩

private theorem lexFork (w u v : Word) :
    (u++false::w).reverse < (v++true::w).reverse := by
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
  generalize w.reverse=l
  induction l with
  | nil => exact List.lex_lt.mp (List.Lex.rel (by decide : false<true))
  | cons i l ih => exact List.lex_lt.mp (List.Lex.cons (List.lex_lt.mpr ih))

-- The encoded words are stored backwards. Compare their bits in reading order.
theorem inversion (x : Tree d a) (y : Tree d b) (e : a []=b []) (m : 2≤a []) :
    ∃ u v : Word, u.length=d ∧ v.length=d ∧ a u=1 ∧ a v=1 ∧ u.reverse<v.reverse ∧
      (send a b d v).reverse<(send a b d u).reverse := by
  obtain ⟨u,f⟩ := firstFork x m
  obtain ⟨v,g⟩ := firstFork y (by omega)
  obtain ⟨s,t⟩ := offDiagonal x y e f g
  have l := f.1
  have r := g.1
  obtain ⟨w,z,L,A,_,_,H⟩ := matchedBelow x y e (by simp;omega) (by simp;omega) s
  obtain ⟨W,Z,R,B,_,_,K⟩ := matchedBelow x y e (by simp;omega) (by simp;omega) t
  refine ⟨_,_,L,R,A,B,lexFork u w W,?_⟩
  rw [K,H]
  exact lexFork v Z z

#print axioms firstFork
#print axioms offDiagonal
#print axioms matchedBelow
#print axioms inversion
end OPAC.Grid
