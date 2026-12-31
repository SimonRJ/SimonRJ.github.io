import CoreEnergy
namespace OPAC.Core
open List

def parity (b : Nat) : Int := b%2
def shade (r b : Nat) : Int := ((b+4-r)/5 : Nat)

theorem parity_charge (x : Shape) :
    total parity (beads x) = total parity (base x.length) +
      (if x.length%2=0 then -bg x else bg x) := by
  induction x with
  | nil => simp [beads,base,zeros,total,bg]
  | cons b x ih =>
    rw [beads,List.length_cons,nextBase,total_cons,total_cons,ih,bg]
    unfold parity
    split <;> split <;> omega

theorem shadeDiff (a k t : Nat) :
    shade ((k+t)%5) (a+t) = shade ((k+t)%5) t + (((a+4-k%5)/5:Nat):Int) := by
  unfold shade
  omega

theorem shade_charge (x : Shape) (k : Nat) :
    total (shade ((k+x.length+4)%5)) (beads x) =
      total (shade ((k+x.length+4)%5)) (base x.length) + content k x := by
  induction x generalizing k with
  | nil => simp [beads,base,zeros,total,content]
  | cons a x ih =>
    rw [beads,List.length_cons,nextBase,total_cons,total_cons,content,
      show (k+(x.length+1)+4)%5=((k+1)+x.length+4)%5 by omega,ih (k+1),
      show ((k+1)+x.length+4)%5=(k+x.length)%5 by omega,shadeDiff]
    omega

theorem evalZeros (m : Nat) (k : Nat) :
    bg (zeros m)=0 ∧ content k (zeros m)=0 := by
  induction m generalizing k with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [show zeros (m+1)=0::zeros m from List.replicate_succ,bg,content,
      (ih k).1,(ih (k+1)).2]
    omega
theorem evalPad (x : Shape) (m k : Nat) :
    bg (x ++ zeros m) = bg x ∧ content k (x ++ zeros m) = content k x := by
  induction x generalizing k with
  | nil => exact evalZeros m k
  | cons a x ih =>
    rw [List.cons_append,bg,content,bg,content,(ih k).1,(ih (k+1)).2]
    exact ⟨rfl,rfl⟩

theorem parity_β {x : Shape} {h : Nat} (u : x.length≤h) :
    total parity (βset h x) = total parity (base h) +
      (if h%2=0 then -bg x else bg x) := by
  rw [βset,parity_charge,show (x++zeros (h-x.length)).length=h by simp [zeros];omega,
    (evalPad _ _ 0).1]

theorem shade_β {x : Shape} {h : Nat} (u : x.length≤h) (k : Nat) :
    total (shade ((k+h+4)%5)) (βset h x) =
      total (shade ((k+h+4)%5)) (base h) + content k x := by
  have a := shade_charge (x++zeros (h-x.length)) k
  rw [show (x++zeros (h-x.length)).length=h by simp [zeros];omega,(evalPad _ _ _).2] at a
  exact a

theorem invariant {x y : Shape} {h : Nat}
    (vx : IsPart x) (vy : IsPart y) (ux : x.length≤h) (uy : y.length≤h)
    (p : Collapse (βset h x) (βset h y)) :
    bg x = bg y ∧
    (∀ k, content k x = content k y + 2*(weight (components (βset h x)):Int)) ∧
    crank x = crank y := by
  have e (k : Nat) : content k x = content k y + 2*(weight (components (βset h x)):Int) := by
    have q := chargeCollapse (shade ((k+h+4)%5)) 2 (by
      intro i _ b
      unfold shade
      omega) (βdesc vx ux) (βdesc vy uy) p
    rw [shade_β ux k,shade_β uy k] at q
    omega
  refine ⟨?_,e,?_⟩
  · have q := chargeCollapse parity 0 (by intro i _ b;unfold parity;omega)
      (βdesc vx ux) (βdesc vy uy) p
    rw [parity_β ux,parity_β uy] at q
    split at q <;> omega
  · dsimp [crank]
    rw [e 0,e 1,e 2,e 3,e 4]
    omega

#print axioms invariant
end OPAC.Core
