import CrankNEW
import DissectGarvan
/-! A short telescoping certificate for the crank difference. Written
in coefficients with no use of infinite series. -/
namespace OPAC.Crank.JZ
open Fibre

def W (k m : Nat) (n : Int) :=
  H k m n - H k m (n-k-1) - PP k (k+m) (n-energy (k+1) m+1)

theorem enNext (k m : Nat) : energy (k+1) m=energy k m+2*k+m+3 := by
  unfold energy;grind

theorem enShift (k m : Nat) : energy k (m+1)=energy k m+k+1 := by
  unfold energy;grind

theorem firstCancellation (k m : Nat) (p : 1≤k) (n : Int) :
    let t := n-energy (k+1) m+1
    H k m n-H k (m+1) n-W k m n = PP k (k+m) t - R k (k+m+1) t := by
  dsimp only
  have e := Rright k (k+m) (by omega) (n-energy k m-k-1)
  simp only [W,H,enNext,enShift,Nat.add_assoc] at *
  rw [show n-↑k-1-energy k m=n-energy k m-k-1 by omega,
    show n-(energy k m+k+1)=n-energy k m-k-1 by omega,
    show n-(energy k m+2*k+m+3)+1=n-energy k m-k-1-↑(k+m+1:Nat) by omega]
  rw [Nat.add_assoc k m 1];omega

theorem secondCancellation (k b : Nat) (p : 1≤k) (s : 1≤b) (t : Int) :
    let X := PP (k+1) (b+1)
    let Y := R (k+1) (b+1)
    PP k b t - R k (b+1) t + (Y (t-1)-Y (t-k-3)) =
      X (t-k-2) - X (t-b-1) + X (t-k-b-2) := by
  dsimp only
  have a := Rnext k (b+1) p t
  have c := Rstep (k+1) (b+1) t
  have d := Rstep (k+1) (b+1) (t-k-1)
  have e := Rstep (k+1) (b+1) (t-k-2)
  have f := PPright k b s t
  have g := PPstep k (b+1) p t
  have h := PPstep k (b+1) p (t-b-1)
  rw [show t-↑(k+1:Nat)=t-k-1 by omega] at a g
  rw [show t-↑(b+1:Nat)=t-b-1 by omega] at f
  rw [show t-b-1-↑(k+1:Nat)=t-k-b-2 by omega] at h
  rw [show t-k-1-1=t-k-2 by omega] at d
  rw [show t-k-2-1=t-k-3 by omega] at e
  omega

theorem telescopeStep (k m : Nat) (p : 1≤k) (n : Int) :
    H k m n-H k (m+1) n=W k m n-W (k+1) m n+bonus k m n := by
  have a := firstCancellation k m p n
  have c := secondCancellation k (k+m) p (by omega) (n-energy (k+1) m+1)
  dsimp only at a c
  let t := n-energy (k+1) m+1
  have e : W (k+1) m n= R (k+1) (k+m+1) (t-1) - R (k+1) (k+m+1) (t-k-3) -
      PP (k+1) (k+m+1) (t-k-↑(k+m:Nat)-5) := by
    unfold W H t
    rw [enNext (k+1),show k+1+m=k+m+1 by omega]
    rw [show n-energy (k+1) m+1-1=n-energy (k+1) m by omega,
        show n-↑(k+1:Nat)-1-energy (k+1) m=n-energy (k+1) m+1-k-3 by omega,
        show n-(energy (k+1) m+2*↑(k+1:Nat)+m+3)+1=n-energy (k+1) m+1-k-↑(k+m:Nat)-5 by omega]
  have g : bonus k m n=
      PP (k+1) (k+m+1) (t-k-2) - PP (k+1) (k+m+1) (t-↑(k+m:Nat)-1) +
        PP (k+1) (k+m+1) (t-k-↑(k+m:Nat)-2) - PP (k+1) (k+m+1) (t-k-↑(k+m:Nat)-5) := by
    unfold bonus delay t
    dsimp only
    have e : n-(energy k m+4+m+3*k)=n-energy (k+1) m+1-k-2 := by rw [enNext];omega
    rw [e];generalize n-energy (k+1) m+1=z
    rw [show z-k-2-m+1=z-↑(k+m:Nat)-1 by omega,
      show z-k-2-m-k=z-k-↑(k+m:Nat)-2 by omega,
      show z-k-↑(k+m:Nat)-2-3=z-k-↑(k+m:Nat)-5 by omega]
  unfold t at e g
  omega

theorem initial (m : Nat) (p : 1≤m) (n : Int) :
    P m (n-m)-P (m+1) (n-↑(m+1:Nat))+W 1 m n=boundary m n := by
  have e := Pstep m p (n-m)
  have g := Rstep 1 (1+m) (n-energy 1 m)
  have h := Rstep 1 (1+m) (n-energy 1 m-1)
  have y (b : Nat) (t : Int) : PP 1 b t=P b t := rfl
  have a : energy 1 m=2*m+3 := by unfold energy;grind
  have b : energy 2 m=3*m+8 := by unfold energy;grind
  simp only [W,H,boundary,a,b,y,show 1+m=m+1 by omega,Int.natCast_succ,Int.natCast_zero,Int.zero_add] at e g h ⊢
  rw [show n-1-1-(2*m+3)=n-(2*m+3)-1-1 by omega,
    show n-(3*m+8)+1=n-m-2*(↑m+1)-5 by omega,
    show n-(↑m+1)=n-m-1 by omega]
  rw [show n-(2*m+3)=n-m-(↑m+1)-2 by omega] at g h ⊢
  rw [show n-m-(↑m+1)-2-1=n-m-(↑m+1)-3 by omega] at g h ⊢
  omega

theorem sumIdentity (m : Nat) (n : Int) (r : Nat) :
    total (List.range r) (fun j => H (j+1) m n) -
      total (List.range r) (fun j => H (j+1) (m+1) n) =
    W 1 m n-W (r+1) m n + total (List.range r) (fun j => bonus (j+1) m n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e (f : Nat → Int) :
        total (List.range (r+1)) f=total (List.range r) f + f r := by
      simp [total,List.range_succ,List.sum_append]
    rw [e,e,e]
    have := telescopeStep (r+1) m (by omega) n
    omega

theorem off (m : Nat) (n : Int) : W (n.toNat+1) m n=0 := by
  have g (k : Nat) : 2*k≤energy k m := by
    have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg (k+m))
    rw [Int.natCast_add] at this
    unfold energy;omega
  have a := g (n.toNat+1)
  have c := g (n.toNat+1+1)
  unfold W H
  rw [Rlow _ _ _ (by omega),Rlow _ _ _ (by omega),PPlow _ _ _ (by omega)];rfl

theorem exactDifference (m : Nat) (n : Int) (p : 1≤m) (h : 2≤n) :
    Tail.M n m-Tail.M n (m+1)=boundary m n+
      total (List.range n.toNat) (fun j => bonus (j+1) m n) := by
  rw [show (m:Int)+1=↑(m+1:Nat) by omega,garvan _ _ h,garvan _ _ h,
    F,F,ite_eq_right (by omega),ite_eq_right (by omega)]
  have e := sumIdentity m n n.toNat
  rw [off] at e
  have := initial m p n
  omega
#print axioms exactDifference
end OPAC.Crank.JZ
