import Dyson

/-!
Durfee coordinates directly in multiplicities. A vector [m₁,...,m_d]
encodes m_j parts of size j. Its sum counts the parts and its mass
counts the boxes. The first vector records columns to the right of
the square, the second rows below it. The inverse removes successive
outer hooks. No bounds on the square size or the partitions are assumed.
-/
namespace OPAC.Durfee
abbrev Code := Shape × Shape

def mass : Shape → Nat
| [] => 0
| m::a => (m::a).sum+mass a

def valid (z : Code) := z.1.length=z.2.length
def size (z : Code) := z.1.length*z.1.length+mass z.1+mass z.2
def diff (z : Code) := (z.1.sum:Int)-z.2.sum

def build : Shape → Shape → Shape
| a::u,b::v => (u.length+1+a+u.sum)::pad (u.length+b+v.sum) (build u v)
| _,_ => []

def decode (z : Code) := build z.1 z.2

theorem buildStats (a b : Shape) (h : a.length=b.length) :
    IsPart (build a b) ∧ width (build a b)=a.length+a.sum ∧
    (build a b).length=a.length+b.sum ∧
    (build a b).sum=a.length*a.length+mass a+mass b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [build,width,IsPart,Valid,mass]
    | cons => simp at h
  | cons a u ih =>
    cases b with
    | nil => simp at h
    | cons b v =>
      obtain ⟨g,w,l,e⟩ := ih v (by simpa using h)
      obtain ⟨p,q,r⟩ := padSpec g (n:=u.length+b+v.sum) (by omega)
      have z := (cutSpec p).2.2.1
      rw [r,q,e] at z
      have s : IsPart (build (a::u) (b::v)) :=
        ⟨by omega,Nat.le_refl _,mono p (by omega)⟩
      refine ⟨s,?_,?_,?_⟩
      · change u.length+1+a+u.sum=_
        simp only [List.length_cons,List.sum_cons];omega
      · rw [build,List.length_cons,q,List.length_cons,List.sum_cons];omega
      · rw [build,List.sum_cons,List.length_cons,mass,mass,List.sum_cons,List.sum_cons,
          Nat.succ_mul,Nat.mul_succ];omega

theorem stats (z : Code) (h : valid z) :
    IsPart (decode z) ∧ (decode z).sum=size z ∧ rank (decode z)=diff z := by
  obtain ⟨g,w,l,e⟩ := buildStats z.1 z.2 h
  exact ⟨g,e,by change (width (build z.1 z.2):Int)-(build z.1 z.2).length=_
                rw [w,l];unfold diff;omega⟩

def read : Nat → Shape → Code
| 0,_ => ([],[])
| _+1,[] => ([],[])
| k+1,x::xs =>
  let z := read k (cut xs)
  ((x-1-z.1.length-z.1.sum)::z.1,(xs.length-z.1.length-z.2.sum)::z.2)

def encode (x : Shape) := read x.length x

theorem readBuild (u v : Shape) (h : u.length=v.length) (k : Nat) (l : u.length≤k) :
    read k (build u v)=(u,v) := by
  induction u generalizing v k with
  | nil =>
    cases v with
    | nil => cases k <;> rfl
    | cons => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      cases k with
      | zero => simp at l
      | succ k =>
        have e : u.length=v.length := by simpa using h
        obtain ⟨g,_,t,_⟩ := buildStats u v e
        obtain ⟨_,q,r⟩ := padSpec g (n:=u.length+b+v.sum) (by omega)
        rw [build,read,r,ih v e k (by simpa using l),q]
        dsimp
        rw [show u.length+1+a+u.sum-1-u.length-u.sum=a by omega,
            show u.length+b+v.sum-u.length-v.sum=b by omega]

theorem readSpec (k : Nat) (x : Shape) (g : IsPart x) (l : x.length≤k) :
    valid (read k x) ∧ decode (read k x)=x := by
  induction k generalizing x with
  | zero =>
    have e : x=[] := List.length_eq_zero_iff.mp (by omega)
    subst x;exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases x with
    | nil => exact ⟨rfl,rfl⟩
    | cons a xs =>
      have t : Valid a xs := g.2.2
      have p : 0<a := g.1
      obtain ⟨v,b,_,r⟩ := cutSpec t
      obtain ⟨u,q⟩ := cap v
      rw [List.length_cons] at l
      obtain ⟨w,e⟩ := ih (cut xs) u (by omega)
      generalize eq : read k (cut xs)=z at w e
      obtain ⟨_,c,d,_⟩ := buildStats z.1 z.2 w
      change build z.1 z.2=cut xs at e
      rw [e] at c d
      rw [read,eq]
      refine ⟨congrArg Nat.succ w,?_⟩
      simp only [decode,build,e]
      rw [show z.1.length+1+(a-1-z.1.length-z.1.sum)+z.1.sum=a by omega,
          show z.1.length+(xs.length-z.1.length-z.2.sum)+z.2.sum=xs.length by omega,r]

theorem forward (x : Shape) (g : IsPart x) :
    valid (encode x) ∧ decode (encode x)=x :=
  readSpec x.length x g (Nat.le_refl _)

theorem backward (z : Code) (h : valid z) :
    IsPart (decode z) ∧ encode (decode z)=z := by
  obtain ⟨g,_,l,_⟩ := buildStats z.1 z.2 h
  exact ⟨g,readBuild z.1 z.2 h _ (by unfold decode;omega)⟩

theorem rankEquiv (n : Nat) (r : Int) (x : Shape) (g : IsPart x) :
    (x.sum=n ∧ rank x=r) ↔ (size (encode x)=n ∧ diff (encode x)=r) := by
  obtain ⟨w,e⟩ := forward x g
  obtain ⟨_,a,b⟩ := stats _ w
  rw [e] at a b;rw [a,b]

#print axioms forward
#print axioms backward
#print axioms stats
#print axioms rankEquiv
end OPAC.Durfee
