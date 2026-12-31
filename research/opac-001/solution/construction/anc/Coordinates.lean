import SelectStrip
import Reflect
namespace Strip
open OPAC
def wrap (l a : Int) (y : Shape) : Shape :=
  (width y+1+a.toNat)::pad (y.length+(l-1-a).toNat) y
def read : D → Shape
| [] => []
| (l,a)::t => wrap l a (read t)
theorem wrapped {l a : Int} (q : 0≤a ∧ a<l) {y : Shape} (v : IsPart y) :
    IsPart (wrap l a y) ∧ cut (wrap l a y).tail=y ∧
    (width (wrap l a y):Int)=width y+1+a ∧
    ((wrap l a y).length:Int)=y.length+l-a ∧
    ((wrap l a y).sum:Int)=y.sum+width y+y.length+l := by
  obtain ⟨p,r,s⟩ := padSpec (ys:=y) v (Nat.le_add_right y.length (l-1-a).toNat)
  have e := (cutSpec p).2.2.1
  rw [s] at e
  unfold wrap
  refine ⟨⟨by omega,Nat.le_refl _,mono p (by omega)⟩,s,?_⟩
  simp only [width,List.headD_cons,List.length_cons,List.sum_cons] at *
  omega
theorem peel {x : Shape} (v : IsPart x) (ne : x≠[]) :
    ∃ l a, (0≤a ∧ a<l) ∧ IsPart (cut x.tail) ∧ x=wrap l a (cut x.tail) := by
  cases x with
  | nil => contradiction
  | cons w xs =>
    have h : Valid w xs := v.2.2
    obtain ⟨g,d,_,e⟩ := cutSpec h
    obtain ⟨u,b⟩ := cap g
    have p := v.1
    let a : Int := (w:Int)-1-width (cut xs)
    refine ⟨a+1+xs.length-(cut xs).length,a,by unfold a;omega,u,?_⟩
    unfold wrap
    rw [List.tail_cons,show width (cut xs)+1+a.toNat=w by unfold a;omega,
       show (cut xs).length+(a+1+xs.length-(cut xs).length-1-a).toNat=xs.length by omega,e]
theorem onto (x : Shape) (v : IsPart x) : ∃ d, shape d ∧ read d=x := by
  induction k : x.length using Nat.strongRecOn generalizing x with
  | ind k ih =>
    by_cases ne : x=[]
    · subst x;exact ⟨[],trivial,rfl⟩
    obtain ⟨l,a,q,u,e⟩ := peel v ne
    have small := (cutSpec (xs:=x.tail) (b:=width x) (by cases x with
      | nil => trivial
      | cons _ _ => exact v.2.2)).2.1
    have t := List.length_pos_iff.mpr ne
    rw [List.length_tail] at small
    obtain ⟨d,b,c⟩ := ih (cut x.tail).length (by omega) _ u rfl
    exact ⟨(l,a)::d,⟨q,b⟩,by rw [read,c,←e]⟩
theorem validRead {d : D} (v : shape d) : IsPart (read d) := by
  induction d with
  | nil => trivial
  | cons z t ih =>
    obtain ⟨l,a⟩ := z;rw [shape] at v
    exact (wrapped v.1 (ih v.2)).1
theorem equalWrap {l a m b : Int} (u : 0≤a ∧ a<l) (v : 0≤b ∧ b<m)
    {y z : Shape} (s : IsPart y) (t : IsPart z) (e : wrap l a y=wrap m b z) :
    l=m ∧ a=b ∧ y=z := by
  obtain ⟨_,p,q,r,_⟩ := wrapped u s
  obtain ⟨_,f,g,h,_⟩ := wrapped v t
  rw [e] at p q r
  rw [f] at p
  subst y;exact ⟨by omega,by omega,rfl⟩
theorem inject {d e : D} (s : shape d) (t : shape e) (a : read d=read e) : d=e := by
  induction d generalizing e with
  | nil => cases e with
    | nil => rfl
    | cons z t => cases z;contradiction
  | cons z d ih =>
    obtain ⟨l,x⟩ := z
    cases e with
    | nil => contradiction
    | cons w e =>
      obtain ⟨m,y⟩ := w
      rw [shape] at s t
      obtain ⟨rfl,rfl,b⟩ := equalWrap s.1 t.1 (validRead s.2) (validRead t.2) a
      rw [ih s.2 t.2 b]
theorem reflectShape {d : D} (s : shape d) : shape (J d) := by
  induction d with
  | nil => trivial
  | cons z t ih =>
    obtain ⟨l,a⟩ := z;rw [shape] at s
    exact ⟨by omega,ih s.2⟩
theorem eqShape {x y : Shape} (v : IsPart x) (u : IsPart y)
    (a : width x=width y) (b : x.length=y.length) (c : cut x.tail=cut y.tail) : x=y := by
  cases x with
  | nil => simpa using b.symm
  | cons w t =>
    cases y with
    | nil => simp at b
    | cons z r =>
      have e := (cutSpec (xs:=t) (b:=w) v.2.2).2.2.2
      have f := (cutSpec (xs:=r) (b:=z) u.2.2).2.2.2
      simp only [width,List.headD_cons,List.length_cons,List.tail_cons] at a b c
      rw [c,show t.length=r.length by omega,f] at e
      rw [a,e]
theorem readJ {d : D} (s : shape d) : conjugate (read d)=read (J d) := by
  induction d with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨l,a⟩ := z;rw [shape] at s
    have v := validRead s.2
    have w := validRead (reflectShape s.2)
    obtain ⟨vx,cx,wx,lx,_⟩ := wrapped s.1 v
    obtain ⟨vy,cy,wy,ly,_⟩ := wrapped (l:=l) (a:=l-1-a) (by omega) w
    obtain ⟨_,wc,lc,_,_⟩ := conjAux _ _ v rfl
    rw [ih s.2] at wc lc
    obtain ⟨u,f,g,_,_⟩ := conjAux _ _ vx rfl
    apply eqShape u vy
    · omega
    · omega
    · rw [conjStep vx (by unfold wrap;intro h;contradiction),List.tail_cons,cy,
          (conjAux _ _ (cap (cutSpec (xs:=wrap l a (read t)) vx).1).1 rfl).2.2.2.2,
          cutTail vx,cx,ih s.2]
theorem rankRead {d : D} (s : shape d) : rank (read d)=score d := by
  induction d with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨l,a⟩ := z;rw [shape] at s
    obtain ⟨_,_,f,g,_⟩ := wrapped s.1 (validRead s.2)
    have e := ih s.2
    change (width (read t):Int)-(read t).length=score t at e
    rw [score,read];change (width (wrap l a (read t)):Int)-((wrap l a (read t)).length:Int)=_
    omega
theorem extent {h : Int} (d : D) (s : shape d) (u : shape (move h d)) :
    (read (move h d)).sum=(read d).sum ∧
    width (read (move h d))+(read (move h d)).length=width (read d)+(read d).length := by
  induction d with
  | nil => exact ⟨rfl,rfl⟩
  | cons z t ih =>
    obtain ⟨l,a⟩ := z;rw [shape] at s
    obtain ⟨_,_,f,g,k⟩ := wrapped s.1 (validRead s.2)
    rw [move] at u ⊢
    split at u <;> rename_i q
    · rw [ite_eq_left q,read,read,And.comm]
      rw [shape] at u
      obtain ⟨_,_,r,b,c⟩ := wrapped u.1 (validRead u.2)
      omega
    · rw [ite_eq_right q,read,read]
      rw [shape] at u
      obtain ⟨_,_,r,b,c⟩ := wrapped u.1 (validRead u.2)
      have := ih s.2 u.2
      omega
#print axioms readJ
#print axioms rankRead
#print axioms extent
