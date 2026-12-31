import TailWingBound

/-! On the two fixed ranks 2 and 3 all polynomial arguments are
nonnegative from 111 onwards. A tighter envelope suffices here. -/
namespace OPAC.Tail.Wing
open OPAC.Durfee.PF

def mass111 : Blocks → Nat
| [] => 0
| (_,r)::s => weight 111 r+mass111 s

theorem row111 {n : Nat} {x : Int} (u : x.natAbs≤n) (v : 111≤n) (h : Nat)
    (r : Durfee.PF.Rows) (d : Nat) (l : r.length≤d+1) :
    111^d*(evalRows h r x).natAbs ≤ weight 111 r*n^d := by
  induction d generalizing r with
  | zero =>
    cases r with
    | nil => simp [evalRows,weight]
    | cons a r =>
      have t : r=[] := by simpa using l
      rw [t,evalRows,evalRows,weight,weight]
      simpa using atBound h a x
  | succ d ih =>
    cases r with
    | nil => simp [evalRows,weight]
    | cons a r =>
      have b := ih r (by simp at l;omega)
      rw [evalRows,weight]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))
      rw [Nat.mul_add,Int.natAbs_mul,Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.mul_comm (peak a)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left v _) (atBound _ _ _)
      · have g := Nat.mul_le_mul_left 111 (Nat.mul_le_mul u b)
        rw [Nat.pow_succ,Nat.pow_succ]
        grind

theorem noise111 {n : Nat} {x : Int} (u : x.natAbs≤n) (v : 111≤n)
    (s : Blocks) (l : s.all (fun (_,r) => decide (r.length≤5))=true) :
    111^4*(quasi s x).natAbs ≤ mass111 s*n^4 := by
  induction s with
  | nil => simp [quasi,mass111]
  | cons a s ih =>
    obtain ⟨h,r⟩ := a
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at l
    rw [quasi,mass111]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))
    rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (row111 u v h r 4 l.1) (ih l.2)

def closeEnough (s : Blocks) (L : Nat) := decide (mass111 s≤L*111^4) &&
  s.all (fun (_,r) => decide (r.length≤5))

theorem closer {d i L : Nat} {p : Durfee.PF.Rows} {s : Blocks} (a : check d i ((1,p)::s)=true)
    (b : closeEnough s L=true) (n x : Int) (h : 111≤n) (l : 0≤x) (v : x≤n) :
    evalRows 1 p x - L*n^4 ≤ scaled*Y d i x ∧
    scaled*Y d i x ≤ evalRows 1 p x+L*n^4 := by
  simp only [closeEnough,Bool.and_eq_true,decide_eq_true_eq] at b
  have g : 111≤n.natAbs := by omega
  have u : (scaled*Y d i x-evalRows 1 p x).natAbs≤L*n.natAbs^4 := by
    rw [exactOfCheck a,Durfee.PF.cut,ite_eq_right (by omega),quasi,
      show evalRows 1 p x + quasi s x - evalRows 1 p x=quasi s x by omega]
    have t := noise111 (x:=x) (by omega) g s b.2
    have e := Nat.mul_le_mul_right (n.natAbs^4) b.1
    rw [Nat.mul_comm L, Nat.mul_assoc] at e
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans t e) (by decide)
  have w : ((scaled*Y d i x-evalRows 1 p x).natAbs:Int)≤↑(L*n.natAbs^4) := by omega
  rw [Int.natCast_mul,Int.natCast_pow,Int.natAbs_of_nonneg (show 0≤n by omega)] at w
  omega

def net (n m : Int) := smoothRaw 1 (n-m)-smoothRaw 2 (n-2*m)+smoothRaw 3 (n-3*m)-
  smoothRaw 4 (n-4*m)+smoothRaw 5 (n-5*m)-6000000*n^4

def firstFive (N m : Nat) :=
  Durfee.D 1 m (N-1)+Durfee.D 2 m (N-4)+Durfee.D 3 m (N-9)+
    Durfee.D 4 m (N-16)+Durfee.D 5 m (N-25)

set_option maxHeartbeats 2000000 in
theorem shortPoly (N m : Nat) (b : 111≤N) (r : m=2 ∨ m=3) :
    net N m≤scaled*firstFive N m := by
  have h : 111≤(N:Int) := by omega
  have t11 := closer (L:=100000) check11 (by decide +kernel) N
    (N-(m:Int)-1) h (by omega) (by omega)
  have t21 := closer (L:=100000) check21 (by decide +kernel) N
    (N-(m:Int)-4) h (by omega) (by omega)
  have t22 := closer (L:=100000) check22 (by decide +kernel) N
    (N-2*(m:Int)-5) h (by omega) (by omega)
  have t31 := closer (L:=100000) check31 (by decide +kernel) N
    (N-(m:Int)-9) h (by omega) (by omega)
  have t32 := closer (L:=100000) check32 (by decide +kernel) N
    (N-2*(m:Int)-10) h (by omega) (by omega)
  have t33 := closer (L:=100000) check33 (by decide +kernel) N
    (N-3*(m:Int)-12) h (by omega) (by omega)
  have t41 := closer (L:=100000) check41 (by decide +kernel) N
    (N-(m:Int)-16) h (by omega) (by omega)
  have t42 := closer (L:=100000) check42 (by decide +kernel) N
    (N-2*(m:Int)-17) h (by omega) (by omega)
  have t43 := closer (L:=100000) check43 (by decide +kernel) N
    (N-3*(m:Int)-19) h (by omega) (by omega)
  have t44 := closer (L:=100000) check44 (by decide +kernel) N
    (N-4*(m:Int)-22) h (by omega) (by omega)
  have t51 := closer (L:=1000000) check51 (by decide +kernel) N
    (N-(m:Int)-25) h (by omega) (by omega)
  have t52 := closer (L:=1000000) check52 (by decide +kernel) N
    (N-2*(m:Int)-26) h (by omega) (by omega)
  have t53 := closer (L:=1000000) check53 (by decide +kernel) N
    (N-3*(m:Int)-28) h (by omega) (by omega)
  have t54 := closer (L:=1000000) check54 (by decide +kernel) N
    (N-4*(m:Int)-31) h (by omega) (by omega)
  have t55 := closer (L:=1000000) check55 (by decide +kernel) N
    (N-5*(m:Int)-35) h (by omega) (by omega)
  rw [net,raw1,raw2,raw3,raw4,raw5]
  simp only [firstFive,Durfee.D,D1,D2,D3,D4,D5,Int.mul_add,Int.mul_sub]
  rw [show ((N-1 : Nat):Int)=(N:Int)-1 by omega]
  rw [show ((N-4 : Nat):Int)=(N:Int)-4 by omega]
  rw [show ((N-9 : Nat):Int)=(N:Int)-9 by omega]
  rw [show ((N-16 : Nat):Int)=(N:Int)-16 by omega]
  rw [show ((N-25 : Nat):Int)=(N:Int)-25 by omega]
  rw [show (N:Int)-1-m=(N:Int)-m-1 by omega]
  rw [show (N:Int)-4-m=(N:Int)-m-4 by omega]
  rw [show (N:Int)-4-2*m-1=(N:Int)-2*m-5 by omega]
  rw [show (N:Int)-9-m=(N:Int)-m-9 by omega]
  rw [show (N:Int)-9-2*m-1=(N:Int)-2*m-10 by omega]
  rw [show (N:Int)-9-3*m-3=(N:Int)-3*m-12 by omega]
  rw [show (N:Int)-16-m=(N:Int)-m-16 by omega]
  rw [show (N:Int)-16-2*m-1=(N:Int)-2*m-17 by omega]
  rw [show (N:Int)-16-3*m-3=(N:Int)-3*m-19 by omega]
  rw [show (N:Int)-16-4*m-6=(N:Int)-4*m-22 by omega]
  rw [show (N:Int)-25-m=(N:Int)-m-25 by omega]
  rw [show (N:Int)-25-2*m-1=(N:Int)-2*m-26 by omega]
  rw [show (N:Int)-25-3*m-3=(N:Int)-3*m-28 by omega]
  rw [show (N:Int)-25-4*m-6=(N:Int)-4*m-31 by omega]
  rw [show (N:Int)-25-5*m-10=(N:Int)-5*m-35 by omega]
  omega

#print axioms shortPoly
end OPAC.Tail.Wing
