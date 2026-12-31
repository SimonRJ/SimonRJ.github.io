import Align
import Safety
namespace OPAC.Engine
open OPAC.Fibre OPAC.Variation.Perm
def reserve (s c d : Nat) := c%2+min (c-c%2) (s-c%2-d%2)
def plan (i : Int) (c d s : Nat) :=
  let a := if i=0 then reserve s c d else 0
  [Block.mk i false c a,Block.mk i true d (if i=0 then s-a else 0)]

theorem planned {a : List Nat} {n h : Nat} {B : Int → Int} (f : limit B n)
    (e : mass a=expand h 1 B) (i : Int) :
    (make a n h i).1=plan i (rest B (get a 0) i).toNat (defect B (get a 0) i).toNat (get a 0) := by
  simp only [make,readB f e,defectEq,rest,plan,reserve]

theorem allocation (s c d : Nat) (cap : s≤c+d) (p : (c+d)%2=s%2)
    (v : c=0 ∨ d=0 ∨ s=c+d) :
    let a := reserve s c d
    a≤s ∧ a≤c ∧ s-a≤d ∧ (c-a)%2=0 ∧ (d-(s-a))%2=0 := by
  unfold reserve
  dsimp only
  rcases v with e|e|e <;> omega

theorem atCenter (B : Int → Int) (s : Nat) (sy : ∀ i, B (-i)=B i)
    (p : B 0%2=(s:Int)%2) (v : Test B s) :
    let c := (rest B s 0).toNat
    let d := (defect B s 0).toNat
    s≤c+d ∧ (c+d)%2=s%2 ∧ (c=0 ∨ d=0 ∨ s=c+d) := by
  obtain ⟨l,w⟩ := v
  specialize l 0
  unfold rest defect at *
  simp only [Int.zero_sub,Int.zero_add,sy 1] at *
  simp at l w ⊢
  omega

theorem centerPlan (B : Int → Int) (s : Nat) (sy : ∀ i, B (-i)=B i)
    (p : B 0%2=(s:Int)%2) (v : Test B s) :
    let l := plan 0 (rest B s 0).toNat (defect B s 0).toNat s
    (∀ b∈l, proper b) ∧ (l.map Block.fixed).sum=s := by
  obtain ⟨a,t,u⟩ := atCenter B s sy p v
  obtain ⟨q,g,j,k,m⟩ := allocation _ _ _ a t u
  simp [plan,proper,g,j,k,m];omega

theorem rowsProper {a : List Nat} {n h : Nat} {B : Int → Int} {X : Type} (A : World X)
    (f : limit B n) (e : mass a=expand h 1 B) (x : A.n=mass a) (u : A.s=get a 0)
    (v : Test B A.s) (i : Int) :
    let l := (make a n h i).1
    (∀ b∈l, proper b) ∧ (l.map Block.fixed).sum=(if i=0 then get a 0 else 0) := by
  rw [planned f e]
  by_cases z : i=0
  · subst i
    have y := centerSymm A h 1 (by decide) ⟨n,f⟩ (x.trans e)
    have p := parity (A:=A) ⟨n,f⟩ (x.trans e)
    rw [u] at p v
    exact centerPlan B _ y p v
  · simp [plan,z,proper]
#print axioms rowsProper
end OPAC.Engine
