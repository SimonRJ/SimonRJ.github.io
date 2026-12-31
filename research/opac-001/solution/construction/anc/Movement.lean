import Coordinates
namespace Strip
open OPAC Classical
-- Count deleted cells hook by hook, with the diagonal square of each hook counted once.
def loss : Nat → Shape → Shape → Int
| 0,_,_ => 0
| k+1,x,y => ((width x-width y:Nat):Int)+((x.length-y.length:Nat):Int)+
    loss k (cut x.tail) (cut y.tail)
theorem selfLoss (k : Nat) (x : Shape) : loss k x x=0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [loss,ih]
noncomputable def first (h : Int) : D → Nat
| [] => 0
| (l,a)::t => if active h l a then 1 else first h t+1
noncomputable def delta (h : Int) : D → Int
| [] => 0
| (l,a)::t => if active h l a then next h l a-a else delta h t
theorem movement {h : Int} (hp : h=2 ∨ h=3) {d : D} (s : shape d) (a : live h d) :
    (delta h d=h+1 ∨ delta h d= -h) ∧
    (width (read (move h d)):Int)=width (read d)+delta h d ∧
    ((read d).length:Int)=(read (move h d)).length+delta h d ∧
    loss d.length (read d) (read (move h d)) = first h d * (delta h d).natAbs := by
  induction d with
  | nil => contradiction
  | cons z t ih =>
    obtain ⟨l,x⟩ := z
    have u := (whole hp _ a s).2.2.1
    rw [shape] at s
    rw [live] at a
    obtain ⟨_,c,w,r,_⟩ := wrapped s.1 (validRead s.2)
    rw [move] at u ⊢
    rw [first,delta,List.length_cons,read]
    by_cases b : active h l x
    · rw [ite_eq_left b] at u
      rw [shape] at u
      obtain ⟨_,e,f,g,_⟩ := wrapped u.1 (validRead u.2)
      simp only [ite_eq_left b,read,loss,c,e,selfLoss,Int.natCast_one,Int.one_mul]
      have m : next h l x-x=h+1 ∨ next h l x-x= -h := by
        obtain ⟨j,q⟩ := b
        rw [nextAt hp q];unfold turn;split <;> omega
      omega
    · rw [ite_eq_right b] at u
      rw [shape] at u
      obtain ⟨_,e,f,g,_⟩ := wrapped u.1 (validRead u.2)
      obtain ⟨p,i,j,k⟩ := ih s.2 (a.resolve_left b)
      simp only [ite_eq_right b,read,loss,c,e,k,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
#print axioms movement
