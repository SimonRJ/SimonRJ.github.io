import Hybrid
import Movement
namespace Strip
open OPAC OPAC.Port.Hybrid.T
abbrev Digit := Int × Int
def goodD (z : Digit) := 0≤z.2 ∧ z.2<z.1
def qty (z : Digit) := (z.1-1).toNat
def pair (a b : Nat) : Digit := (↑a+↑b+1,a)
@[simp] theorem pairQty (a b : Nat) : qty (pair a b)=a+b := by simp [qty,pair];omega
@[simp] theorem pairEq (a b c d : Nat) : pair a b=pair c d ↔ a=c ∧ b=d := by
  simp only [pair,Prod.ext_iff];omega
theorem okPair (a b : Nat) : goodD (pair a b) := by unfold goodD pair;simp only;omega
def mass : D → Nat
| [] => 0
| z::d => qty z + mass d
def wt (i : Nat) : D → Nat
| [] => 0
| z::d => i*qty z + wt (i+1) d
def cost (d : D) := d.length*d.length+wt 1 d
theorem shiftWt (i j : Nat) (d : D) : wt (i+j) d=wt i d+j*mass d := by
  induction d generalizing i with
  | nil => simp [wt,mass]
  | cons z t ih =>
    rw [wt,wt,mass,show i+j+1=i+1+j by omega,ih];grind
theorem boundWt (d : D) (i : Nat) : wt i d≤(i+d.length)*mass d := by
  induction d generalizing i with
  | nil => simp [wt,mass]
  | cons z t ih =>
    rw [wt,mass,List.length_cons]
    have := ih (i+1)
    have k := Nat.mul_le_mul_right (qty z) (show i≤i+(t.length+1) by omega)
    rw [Nat.mul_add,show i+(t.length+1)=i+1+t.length by omega] at *
    omega
theorem measure {d : D} (v : shape d) :
    width (read d)+(read d).length=2*d.length+mass d ∧ (read d).sum=cost d := by
  induction d with
  | nil => exact ⟨rfl,rfl⟩
  | cons z t ih =>
    obtain ⟨l,a⟩ := z
    rw [shape] at v
    obtain ⟨_,_,w,b,s⟩ := wrapped v.1 (validRead v.2)
    obtain ⟨u,c⟩ := ih v.2
    rw [read,List.length_cons,mass]
    have e : cost ((l,a)::t)=cost t+2*t.length+1+qty (l,a)+mass t := by
      unfold cost;rw [List.length_cons,wt,shiftWt 1 1];grind
    rw [e];unfold qty at *;simp only at *;omega
def thin (M : Nat) (z : Digit) := -(M:Int)<2*z.2-z.1+1 ∧ 2*z.2-z.1+1<M
def narrow (M : Nat) : Nat → D → Prop
| 0,_ => True
| _+1,[] => True
| k+1,z::d => thin M z ∧ narrow M k d
theorem failure {h : Int} (hp : h=2 ∨ h=3) {d : D} (s : shape d) (a : ¬live h d) (k : Nat) :
    narrow 14 k d := by
  induction k generalizing d with
  | zero => trivial
  | succ k ih =>
    cases d with
    | nil => trivial
    | cons z t =>
      obtain ⟨l,x⟩ := z;rw [shape] at s;rw [live] at a
      have := window hp s.1 (fun b => a (.inl b))
      exact ⟨by unfold thin;simp only;omega,ih s.2 (fun b => a (.inr b))⟩
