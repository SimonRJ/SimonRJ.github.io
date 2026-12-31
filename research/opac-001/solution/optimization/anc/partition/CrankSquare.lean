import CrankReflection
import Reflections
/-! Durfee coordinates for self-conjugate partitions.
Removing the first row and column removes the ones from the excess
diagram and subtracts one from its remaining parts. -/
namespace OPAC.Crank
open Port Fibre

def inner (x : Shape) := cut x.tail

theorem tailValid {x : Shape} (h : IsPart x) : Valid (width x) x.tail := by
  cases x with
  | nil => trivial
  | cons a l => exact h.2.2

theorem innerConj {x : Shape} (h : IsPart x) :
    inner (conjugate x)=conjugate (inner x) := by
  have e : (conjugate x).tail=conjugate (cut x) := by
    by_cases t : x=[]
    · subst x;rfl
    · rw [conjStep h t];rfl
  unfold inner
  rw [e,(conjAux _ _ (cap (cutSpec h).1).1 rfl).2.2.2.2,cutTail h]

theorem selfIff {x : Shape} (h : IsPart x) :
    conjugate x=x ↔ width x=x.length ∧ conjugate (inner x)=inner x := by
  obtain ⟨v,r,l,_⟩ := conjAux _ _ h rfl
  constructor
  · intro e;rw [e] at r;rw [←innerConj h,e];exact ⟨r,rfl⟩
  · rintro ⟨s,u⟩
    have t := (cutSpec (tailValid v)).2.2.2
    rw [List.length_tail,l,s,←List.length_tail,←show inner (conjugate x)=cut (conjugate x).tail from rfl,
      innerConj h,u] at t
    have e : x.tail=(conjugate x).tail := (cutSpec (tailValid h)).2.2.2.symm.trans t
    rw [←s] at r
    rw [s] at l
    generalize conjugate x=y at l r e ⊢
    cases x <;> cases y <;> simp [width] at l r e ⊢ <;> grind

def square : Nat → Shape → Shape
| 0,_ => []
| r+1,m => (r+1+m.length)::pad (r+m.length) (square r (cut m))

theorem squareSpec {r : Nat} {m : Shape} (h : Valid r m) :
    IsPart (square r m) ∧ conjugate (square r m)=square r m ∧
    (square r m).length=r+m.length ∧
    (square r m).sum=r*r+2*m.sum := by
  induction r generalizing m with
  | zero =>
    have e : m=[] := by cases m <;> simp [Valid] at * <;> omega
    subst m;exact ⟨trivial,rfl,rfl,rfl⟩
  | succ r ih =>
    obtain ⟨t,l,s,_⟩ := cutSpec h
    obtain ⟨g,e,d,f⟩ := ih t
    have w := (selfIff g).mp e
    obtain ⟨v,b,c⟩ := padSpec g (n:=r+m.length) (by omega)
    have x : IsPart (square (r+1) m) := by
      rw [square]
      exact ⟨by omega,Nat.le_refl _,mono v (by omega)⟩
    have y : (square (r+1) m).length=r+1+m.length := by rw [square,List.length_cons];omega
    refine ⟨x,(selfIff x).mpr ⟨?_,?_⟩,y,?_⟩
    · rw [y,square];rfl
    · rw [square,inner,List.tail_cons,c,e]
    · have a := (cutSpec v).2.2.1
      rw [c,b,f] at a
      rw [square,List.sum_cons,Nat.succ_mul,Nat.mul_succ];omega

theorem squareInner {r : Nat} {m : Shape} (h : Valid (r+1) m) :
    inner (square (r+1) m)=square r (cut m) := by
  obtain ⟨t,l,_⟩ := cutSpec h
  obtain ⟨g,_,d,_⟩ := squareSpec t
  exact (padSpec g (n:=r+m.length) (by omega)).2.2

/-- Read from the inside out. The number of excess columns at each
level is determined by the outer length and the inner square size. -/
def extract : Nat → Shape → Nat × Shape
| 0,_ => (0,[])
| _+1,[] => (0,[])
| k+1,_::xs =>
  let w := extract k (cut xs)
  (w.1+1,pad (xs.length-w.1) w.2)

theorem extractSquare {r k : Nat} {m : Shape} (h : Valid r m) (l : r≤k) :
    extract k (square r m)=(r,m) := by
  induction r generalizing k m with
  | zero =>
    have e : m=[] := by cases m <;> simp [Valid] at * <;> omega
    subst m; cases k <;> rfl
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨t,_,_,e⟩ := cutSpec h
      have z := squareInner h
      have b := (squareSpec h).2.2.1
      rw [square,inner,List.tail_cons] at z
      rw [square,List.length_cons] at b
      rw [square,extract,z,ih t (by omega)]
      dsimp
      rw [show (pad (r+m.length) (square r (cut m))).length-r=m.length by omega,e]

theorem extractSpec {k : Nat} {x : Shape} (h : IsPart x) (s : conjugate x=x) (l : x.length≤k) :
    Valid (extract k x).1 (extract k x).2 ∧ square (extract k x).1 (extract k x).2=x := by
  induction k generalizing x with
  | zero =>
    have e : x=[] := by cases x <;> simp_all
    subst x;exact ⟨trivial,rfl⟩
  | succ k ih =>
    cases x with
    | nil => exact ⟨trivial,rfl⟩
    | cons a xs =>
      obtain ⟨t,d,_,e⟩ := cutSpec (tailValid h)
      obtain ⟨w,u⟩ := (selfIff h).mp s
      change a=xs.length+1 at w
      change (cut xs).length≤xs.length at d
      rw [List.length_cons] at l
      obtain ⟨v,g⟩ := ih (cap t).1 u (by change (cut xs).length≤k;omega)
      change Valid (extract k (cut xs)).1 (extract k (cut xs)).2 at v
      have c := (squareSpec v).2.2.1
      change square (extract k (cut xs)).1 (extract k (cut xs)).2=cut xs at g
      rw [g] at c
      obtain ⟨b,r,f⟩ := padSpec v (n:=xs.length-(extract k (cut xs)).1) (by omega)
      rw [extract]
      dsimp only
      refine ⟨b,?_⟩
      rw [square,f,g,r,show (extract k (cut xs)).1+1+(xs.length-(extract k (cut xs)).1)=a by omega,
        show (extract k (cut xs)).1+(xs.length-(extract k (cut xs)).1)=xs.length by omega]
      exact congrArg (List.cons a) e

abbrev Durfee (n : Nat) :=
  {d : Nat × Shape // Valid d.1 d.2 ∧ d.1*d.1+2*d.2.sum=n}

def fromSquare {n : Nat} (d : Durfee n) : Dihedral.SelfConj n :=
  ⟨⟨square d.val.1 d.val.2,(squareSpec d.property.1).1,
    (squareSpec d.property.1).2.2.2.trans d.property.2⟩,Subtype.ext (squareSpec d.property.1).2.1⟩

def toSquare {n : Nat} (x : Dihedral.SelfConj n) : Durfee n :=
  ⟨extract x.val.val.length x.val.val,by
    obtain ⟨v,e⟩ := extractSpec x.val.property.1 (congrArg Subtype.val x.property) (Nat.le_refl _)
    have a := (squareSpec v).2.2.2
    rw [e] at a
    exact ⟨v,a.symm.trans x.val.property.2⟩⟩

def squareCoordinates (n : Nat) : Bij (Dihedral.SelfConj n) (Durfee n) where
  f := toSquare
  g := fromSquare
  left x := Subtype.ext (Subtype.ext
    (extractSpec x.val.property.1 (congrArg Subtype.val x.property) (Nat.le_refl _)).2)
  right d := Subtype.ext (extractSquare d.property.1 (by unfold fromSquare;dsimp only;rw [(squareSpec d.property.1).2.2.1];omega))

#print axioms squareCoordinates
end OPAC.Crank
