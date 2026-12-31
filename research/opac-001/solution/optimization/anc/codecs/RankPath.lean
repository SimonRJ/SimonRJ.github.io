import Reflect
import PathCount
namespace OPAC.RankPath
open PartitionDP

def encode : Nat → Shape → Word
| 0,_ => []
| _+1,[] => []
| d+1,w::l => (w-1,l.length)::encode d (cut l)
def decode : Word → Shape
| [] => []
| (a,b)::t => (a+1)::pad b (decode t)
def legal : Nat → Nat → Word → Prop
| _,_,[] => True
| u,v,(a,b)::t => a<u ∧ b<v ∧ legal a b t
def area : Word → Nat
| [] => 0
| (a,b)::t => a+b+1+area t
theorem encodeSpec (d u v : Nat) (x : Shape) (h : Valid u x) (b : x.length≤v) (f : x.length≤d) :
    legal u v (encode d x) ∧ decode (encode d x)=x ∧ area (encode d x)=x.sum := by
  induction d generalizing x u v with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (by omega : x.length=0)
    subst x;exact ⟨trivial,rfl,rfl⟩
  | succ d ih =>
    cases x with
    | nil => exact ⟨trivial,rfl,rfl⟩
    | cons w l =>
      obtain ⟨a,c,g⟩ := h
      obtain ⟨j,k,r,t⟩ := cutSpec g
      rw [List.length_cons] at b f
      obtain ⟨e,y,z⟩ := ih (w-1) l.length (cut l) j k (by omega)
      rw [encode,legal,decode,area,y,t,z,List.sum_cons]
      exact ⟨⟨by omega,by omega,e⟩,by rw [Nat.sub_add_cancel a],by omega⟩
theorem decodeSpec (p : Word) (d u v : Nat) (h : legal u v p) (f : v≤d) :
    Valid u (decode p) ∧ (decode p).length≤v ∧ encode d (decode p)=p := by
  induction p generalizing d u v with
  | nil => cases d <;> exact ⟨trivial,Nat.zero_le _,rfl⟩
  | cons x p ih =>
    rcases x with ⟨a,b⟩
    rw [legal] at h
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨j,k,l⟩ := ih d a b h.2.2 (by omega)
      obtain ⟨m,t,r⟩ := padSpec j k
      rw [decode,encode,t,r,l,List.length_cons,t]
      exact ⟨⟨by omega,h.1,m⟩,h.2.1,rfl⟩

theorem countsRows (p : Word) (r a b : Nat) :
    accept true ⟨.free,r,a,b,0⟩ p ↔ legal a b p ∧ area p=r := by
  induction p generalizing r a b with
  | nil => simp [accept,terminal,legal,area,eq_comm]
  | cons x p ih =>
    rcases x with ⟨i,j⟩
    simp [accept,step,legal,area]
    constructor
    · rintro ⟨w,⟨l,rfl⟩,e⟩;rw [ih] at e;exact ⟨⟨l.1,l.2.1,e.1⟩,by omega⟩
    · rintro ⟨⟨l,g,v⟩,e⟩;exact ⟨_,⟨⟨l,g,by omega⟩,rfl⟩,(ih _ _ _).mpr ⟨v,by omega⟩⟩

def swap (p : Word) := p.map Prod.swap
theorem mirror (d : Nat) (x : Shape) (h : IsPart x) :
    encode d (conjugate x)=swap (encode d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases x with
    | nil => rfl
    | cons w l =>
      have ne : w::l≠[] := by simp
      have a := (cap (cutSpec (xs:=w::l) h).1).1
      have t := (conjAux _ _ a rfl).2.2.2.2
      have k := (conjAux _ _ a rfl).2.2.1
      rw [widthCut h] at k
      rw [conjStep h ne,encode,t,cutTail h,List.tail_cons,ih _ (cap (cutSpec (b:=w) (xs:=l) h.2.2).1).1,
        k,encode]
      simp [swap,width]
#print axioms countsRows
#print axioms encodeSpec
#print axioms decodeSpec
#print axioms mirror
end OPAC.RankPath
