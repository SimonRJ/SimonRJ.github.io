import DissectCompPattern
/-! Convexity and the relaxed theta estimate on unrestricted integer degrees. -/
namespace OPAC.Core.Charges.Comp
set_option maxHeartbeats 3000000

theorem degShift (n : Nat) (x : Five) (k : Nat) :
    deg (n+50*k) x=deg n x+10*k := by unfold deg;omega

theorem eLow (j t : Int) (u : t<0) : E j t=0 := by
  simp only [E,tau3,coeff,ite_eq_left u,ite_eq_left (show t-2<0 by omega),Int.sub_zero]

theorem eNN (j t : Int) : 0≤E j t := by
  by_cases v : t<0
  · rw [eLow _ _ v];omega
  have q : 10<three.Q := by decide
  obtain ⟨h,d⟩ := actualEq three t (by omega)
  have a := evenPositive h j three (by decide) (by decide) (by decide)
  rwa [threeEq h j,d] at a

theorem eFirst (j t : Int) (k : Nat) : E j t≤E j (t+10*k) := by
  by_cases v : t<0
  · rw [eLow _ _ v];exact eNN _ _
  have q : 10<three.Q := by decide
  obtain ⟨h,d⟩ := actualEq three t (by omega)
  have a := Efirst h j three (by decide) (by decide) k
  rw [threeEq h j,threeEq (by omega : (actual three t+50*k)%5=4) j,degShift,d] at a
  exact a

theorem eStep (j t : Int) (k : Nat) :
    E j (t+10)-E j t ≤ E j (t+10*k+10)-E j (t+10*k) := by
  by_cases v : t< -10
  · rw [eLow _ _ (by omega),eLow _ _ (by omega)]
    have a := eFirst j (t+10*k) 1
    rw [show t+10*k+10*↑(1:Nat)=t+10*k+10 by omega] at a
    omega
  have q : 10<three.Q := by decide
  obtain ⟨h,d⟩ := actualEq three t (by omega)
  have a := Esecond h j three (by decide) (by decide) 1 k
  rw [threeEq (by omega : (actual three t+50*1)%5=4),threeEq h,
    threeEq (by omega : (actual three t+50*k+50*1)%5=4),
    threeEq (by omega : (actual three t+50*k)%5=4),degShift,degShift,degShift,d] at a
  simpa only [Int.natCast_one,Int.mul_one] using a

theorem eMid (j t : Int) (k : Nat) :
    2*E j t≤E j (t-10*k)+E j (t+10*k) := by
  induction k with
  | zero => simp;omega
  | succ k ih =>
    have a := eStep j (t-10*↑(k+1:Nat)) (2*k+1)
    rw [show t-10*↑(k+1:Nat)+10=t-10*k by omega,
        show t-10*↑(k+1:Nat)+10*↑(2*k+1:Nat)=t+10*k by omega,
        show t+10*k+10=t+10*↑(k+1:Nat) by omega] at a
    omega

theorem ePair (j t b c : Int) (p : b%2=0) (r : c%2=0) (h : 0≤b+c) :
    2*E j t≤E j (t+5*b)+E j (t+5*c) := by
  have y : 2*E j t≤E j (t+5*b)+E j (t-5*b) := by
    have a := eMid j t (b/2).natAbs
    by_cases e : 0≤b
    · rw [show t-10*(b/2).natAbs=t-5*b by omega,show t+10*(b/2).natAbs=t+5*b by omega] at a
      omega
    · rw [show t-10*(b/2).natAbs=t+5*b by omega,show t+10*(b/2).natAbs=t-5*b by omega] at a
      exact a
  have v := eFirst j (t-5*b) ((b+c)/2).toNat
  rw [show t-5*b+10*((b+c)/2).toNat=t+5*c by omega] at v
  omega

def Relaxed := ∀ {n : Nat}, n%5=4 → ∀ (j : Int) (x : Five), x.sum=1 → x.e=1 →
    theta n j x.T ≤ theta (n+10) j x

theorem aAndE (u : Relaxed) (j t : Int) : 0≤A j t+E j (t-1) := by
  have e : tau3 j (t-3)≤tau5 j t := by
    by_cases z : t-3<0
    · rw [tau3,coeff,ite_eq_left z];exact coeffNN _ _ _
    have q : 0<five.Q := by decide
    obtain ⟨h,d⟩ := actualEq five (t-2) (by omega)
    have m := u h j five (by decide) (by decide)
    have g := show (actual five (t-2)+10)%5=4 by omega
    have y : deg (actual five (t-2)+10) five=t := by unfold deg at *;omega
    rw [pattern10101 h j _ (by decide) (by decide),pattern11111 g j _ (by decide) (by decide),
      degT _ (by decide),d,y,show t-2-five.e=t-3 by have : five.e=1 := rfl;omega] at m
    exact m
  rw [A,E,show t-1-2=t-3 by omega]
  omega

#print axioms eMid
#print axioms ePair
#print axioms aAndE
