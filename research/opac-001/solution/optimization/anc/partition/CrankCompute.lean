import CrankRecurrence
/-! Small crank coefficients evaluated by a terminating recurrence.
The numerals are evaluated by the Lean kernel. -/
namespace OPAC.Crank.Tail
open OPAC.Tail.Packed
def part (m : Nat) := digit (2^130) (allP (2^130) 130 130) m
def self (m : Nat) := digit (2^130) (allS (2^130) 130 65) m
def accum : Nat → Nat → Nat → Int
| 0,_,_ => 0
| f+1,n,m => if m≤n then (part (n-m):Int) - accum f (n-m) (m+1) else 0

def mass (n m : Nat) : Int :=
  if m=0 then (part n:Int)-2*accum n n 1
  else accum n n m - accum n n (m+1)

def indicator (i j : Int) : Int := if i=j then 1 else 0

def wt (p b n m : Nat) : Int :=
  if b=1 then mass n m-indicator n m+indicator ((n:Int)-p) m+indicator ((p:Int)-n) m
  else mass n m

def qsum (p b n : Nat) : Nat → Nat → Int
| 0,_ => 0
| f+1,m =>
  if n<m then 0 else wt p b n m-wt p b n (m+b)+qsum p b n f (m+p*b)

def c (p b n j : Nat) := qsum p b n (n+1) (j+start p b)

def deficit (n : Nat) := n=9 ∨ n=12 ∨ n=17

def tied (p b n : Nat) :=
    (p=5 ∧ (n=4 ∨ n=14 ∨ (b=1 ∧ n=19))) ∨ (p=7 ∧ (n=5 ∨ n=19)) ∨
      (p=11 ∧ n=6)
instance (n : Nat) : Decidable (deficit n) := by unfold deficit;infer_instance
instance (p b n : Nat) : Decidable (tied p b n) := by unfold tied;infer_instance

def check (p b n : Nat) :=
  let d := c p b n 0-(self n:Int)
  decide (if deficit n then d= -2 ∧ c p b n b=1
          else if tied p b n then d=0 else 0<d) &&
    (List.range (n+1)).all (fun i => decide (0≤c p b n i))

theorem partSpec {m : Nat} (l : m<130) : part m=OPAC.Tail.P m := allPRead 130 _ l
theorem selfSpec {m : Nat} (l : m<130) : self m=OPAC.Tail.s m := allSRead 130 _ l

theorem accumSpec (f n m : Nat) (p : 0<m) (t : n<130) (l : n≤f) :
    accum f n m=A n m := by
  induction f generalizing n m with
  | zero => rw [accum,Aempty _ _ (by omega)]
  | succ f ih =>
    rw [accum]
    split
    next b =>
      have g := alternating n (m-1)
      rw [Nat.sub_add_cancel p,Int.natCast_sub p,Int.natCast_one,Int.sub_add_cancel,
        show (m:Int)-1+2=↑(m+1:Nat) by omega,←Int.natCast_sub b,P0,
        ite_eq_right (by omega),Int.toNat_natCast] at g
      rw [partSpec (by omega),ih _ _ (by omega) (by omega) (by omega),g]
    next => rw [Aempty _ _ (by omega)]

theorem massSpec (n m : Nat) (t : n<130) : mass n m=M n m := by
  unfold mass
  split
  next h =>
    subst m
    have e := totalA n
    rw [P0,ite_eq_right (by omega),Int.toNat_natCast] at e
    rw [partSpec t,accumSpec _ _ _ (by decide) t (by omega),←Astep _ _ (by omega)]
    simp only [Int.natCast_zero,Int.natCast_one,Int.zero_add];omega
  next h =>
    rw [accumSpec _ _ _ (by omega) t (by omega),
      accumSpec _ _ _ (by omega) t (by omega),Int.natCast_succ,Astep _ _ (by omega)]

theorem wtSpec {n : Nat} (v : 2≤n) (hn : n<130) (p b m : Nat) :
    wt p b n m=(family v p b).n m := by
  have e : mass n m=(ordinary v).n m := by
    rw [massSpec _ _ hn,M];simp only [Int.toNat_natCast,dite_eq_left v]
  unfold wt family
  split
  · rw [e,Variation.Perm.crankRestore v p]
    unfold Variation.Perm.restoreTerm indicator Fibre.ind
    have h : -((n:Int)-p)=(p:Int)-n := by omega
    rw [h,ite_eq_right (show -(n:Int)≠m by omega)]
    omega
  · exact e
end OPAC.Crank.Tail
