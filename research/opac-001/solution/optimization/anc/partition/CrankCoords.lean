import CrankSplit
namespace OPAC.Crank

/-- On an edge the Boolean chooses the side without ones (true)
or its partner without any part strictly larger than u (false). -/
inductive Data where
| edge (u : Nat) (a : Shape) (side : Bool)
| core (u : Nat) (a : Shape) (v : Nat) (b : Shape) (e : Nat)
deriving DecidableEq, Repr

namespace Data
def ok : Data → Prop
| edge u a _ => 2≤u ∧ Bare u a
| core u a v b _ => 0<u ∧ Bare u a ∧ 0<v ∧ Bare v b

def size : Data → Nat
| edge u a _ => u+a.sum
| core u a v b e => u*v+u+v+a.sum+b.sum+e

def reflect : Data → Data
| edge u a side => edge u a (!side)
| core u a v b e => core v b u a e

def load : Data → Int
| edge u _ true => u
| edge u _ false => -(u:Int)
| core u _ v _ _ => (v:Int)-u

def rows : Data → Shape
| edge u a true => u::a
| edge u a false => add a u
| core u a v b e => add (join u (pad v (conjugate (add b e))) a) u

def encodeCore (u : Nat) (z a : Shape) : Data :=
  let y := conjugate (cut z)
  core u a z.length (strip y) (ones y)

def encode (x : Shape) : Data :=
  let u := ones x
  let a := strip x
  let z := upper u a
  if u=0 then edge (width x) x.tail true
  else if z=[] then edge u a false
  else encodeCore u z (lower u a)

theorem encodeCoreSpec {u : Nat} {a z : Shape}
    (p : 0<u) (h : Bare u a) (v : IsPart z) (q : z≠[]) :
    (encodeCore u z a).ok ∧ (encodeCore u z a).rows=add (join u z a) u := by
  obtain ⟨t,b,_,r⟩ := cutSpec v
  obtain ⟨g,w,_⟩ := conjAux _ _ (cap t).1 rfl
  obtain ⟨f,e⟩ := stripSpec (mono g (show width (conjugate (cut z)) ≤ z.length by omega))
  refine ⟨⟨p,h,List.length_pos_iff.mpr q,f⟩,?_⟩
  simp only [encodeCore,rows,e,(conjugation _ (cap t).1).2.2.2,r]

theorem onto {x : Shape} (v : IsPart x) (t : 2≤x.sum) :
    ∃ d : Data, d.ok ∧ d.rows=x := by
  obtain ⟨g,e⟩ := stripSpec v
  by_cases p : ones x=0
  · rw [p] at e
    simp [add] at e
    rw [e] at g
    cases x with
    | nil => simp at t
    | cons i x =>
      obtain ⟨⟨_,_,h⟩,w⟩ := g
      rw [List.forall_mem_cons] at w
      exact ⟨edge i x true,⟨w.1,h,w.2⟩,rfl⟩
  obtain ⟨r,b,c⟩ := splitSpec g (ones x)
  by_cases z : upper (ones x) (strip x)=[]
  · rw [z] at c
    change lower (ones x) (strip x) = strip x at c
    rw [c] at b
    have h : 2 ≤ ones x := by
      by_cases a : strip x=[]
      · rw [a] at e
        have := (addSpec b (by omega) (ones x)).2.2.2
        rw [a,e] at this; simp at this;omega
      · cases k : strip x with
        | nil => contradiction
        | cons i l =>
          rw [k] at b
          have := b.2 i (by simp)
          have := b.1.2.1
          omega
    exact ⟨edge (ones x) (strip x) false,⟨h,b⟩,e⟩
  · obtain ⟨f,l⟩ := encodeCoreSpec (by omega) b (cap r).1 z
    exact ⟨_,f,by rw [l,c,e]⟩

theorem rowsSpec {d : Data} (h : d.ok) :
    IsPart d.rows ∧ encode d.rows=d ∧ d.rows.sum=d.size := by
  cases d with
  | edge u a side =>
    obtain ⟨p,b⟩ := h
    cases side with
    | true =>
      have v : IsPart (u::a) := ⟨by omega,Nat.le_refl _,b.1⟩
      have g : Bare u (u::a) := ⟨v,List.forall_mem_cons.mpr ⟨p,b.2⟩⟩
      have s : ones (u::a)=0 := by simpa [add] using (addSpec g (by omega) 0).2.2.1
      exact ⟨v,by simp [rows,encode,s,width],rfl⟩
    | false =>
      obtain ⟨v,a1,a2,a3⟩ := addSpec b (by omega) u
      have e : upper u a=[] := by simpa [join] using
        (joinSpec (d:=0) (z:=[]) trivial b (by omega)).2.1
      exact ⟨(cap v).1,by simp [rows,encode,a1,a2,e,show u≠0 by omega],
        by rw [rows,size,a3,Nat.add_comm]⟩
  | core u a v b e =>
    obtain ⟨p,g,q,h⟩ := h
    obtain ⟨t,k,l,m⟩ := addSpec h q e
    obtain ⟨w,_,len,s,_⟩ := conjAux _ _ (cap t).1 rfl
    obtain ⟨r,f,c⟩ := padSpec w (show (conjugate (add b e)).length ≤ v by
      rw [len];exact (cap t).2)
    obtain ⟨y,z,i,j⟩ := joinSpec r g p
    obtain ⟨d,a1,a2,a3⟩ := addSpec y (by omega) u
    refine ⟨(cap d).1,?_,?_⟩
    · have nz : pad v (conjugate (add b e)) ≠ [] := List.length_pos_iff.mp (by omega)
      simp only [rows,encode,a1,a2,ite_eq_right (show u≠0 by omega),z,ite_eq_right nz,
        i,encodeCore,c,(conjugation _ (cap t).1).2.2.2,f,k,l]
    · have t' := (cutSpec r).2.2.1
      rw [c,f,s,m] at t'
      rw [rows,a3,j,f,size]
      omega

theorem encodeSpec {x : Shape} (v : IsPart x) (t : 2≤x.sum) :
    (encode x).ok ∧ (encode x).rows=x ∧ (encode x).size=x.sum := by
  obtain ⟨d,h,rfl⟩ := onto v t
  rw [(rowsSpec h).2.1]
  exact ⟨h,rfl,(rowsSpec h).2.2.symm⟩

theorem reflectSpec (d : Data) (h : d.ok) :
    d.reflect.ok ∧ d.reflect.size=d.size ∧ d.reflect.reflect=d ∧ d.reflect.load= -d.load := by
  cases d with
  | edge u a side => cases side <;> simp [reflect,size,load] <;> exact h
  | core u a v b e =>
    obtain ⟨p,g,q,f⟩ := h
    exact ⟨⟨q,f,p,g⟩,by simp only [reflect,size,Nat.mul_comm v u];omega,rfl,
      by simp only [reflect,load];omega⟩
end Data

def crank (x : Shape) : Int :=
  if ones x=0 then width x else ((x.filter fun i => ones x<i).length:Int)-ones x

theorem loadCrank (x : Shape) : (Data.encode x).load=crank x := by
  unfold Data.encode crank
  dsimp only
  by_cases p : ones x=0
  · rw [ite_eq_left p,ite_eq_left p,Data.load]
  rw [ite_eq_right p,ite_eq_right p,←largeCount _ (by omega)]
  split
  · rename_i e;rw [Data.load,e,List.length_nil];omega
  · rfl

#print axioms Data.encodeSpec
#print axioms Data.reflectSpec
#print axioms loadCrank
end OPAC.Crank
