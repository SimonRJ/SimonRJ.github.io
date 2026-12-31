import DissectCompConvex

/-!
Reduction of the exceptional slots to Xiong's three local theta
inequalities and monotonicity of the two target kernels at step 10.
The arguments use original theta degree, before the factor of five
in the conversion to partition size.
-/
namespace OPAC.Core.Charges.Comp
set_option maxHeartbeats 3000000

structure Local : Prop where
  ba : ∀ j t : Int, 0≤B j t+A j (t-3)
  ca : ∀ j t : Int, 0≤C j t+Ap j (t-3)
  ae : ∀ j t : Int, 0≤Ap j t+2*E j (t-6)
  bm : ∀ j t : Int, B j t≤B j (t+10)
  cm : ∀ j t : Int, C j t≤C j (t+10)

theorem raise (f : Int → Int) (l : ∀ t, f t≤f (t+10)) (t : Int) (k : Nat) :
    f t≤f (t+10*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show t+10*↑(k+1:Nat)=t+10*k+10 by omega]
    exact Int.le_trans ih (l _)

theorem shiftV (r : Local) (j t b c : Int) (q : b%2=c%2) (w : b+c<0) :
    0≤A j t+B j (t-7-5*(b+c)) ∧ 0≤Ap j t+C j (t-7-5*(b+c)) := by
  let k := ((-b-c-2)/2).toNat
  have g : t+3+10*k=t-7-5*(b+c) := by unfold k;omega
  have u := raise (B j) (r.bm j) (t+3) k
  have v := raise (C j) (r.cm j) (t+3) k
  have a := r.ba j (t+3);have d := r.ca j (t+3)
  rw [g] at u v
  rw [Int.add_sub_cancel] at a d;omega

theorem shiftW (u : Relaxed) (j t b : Int) (q : b%2=1) (v : 1≤b) :
    0≤A j t+E j (t-6+5*b) := by
  have a := aAndE u j t
  have y := eFirst j (t-1) ((b-1)/2).toNat
  rw [show t-1+10*((b-1)/2).toNat=t-6+5*b by omega] at y
  omega

theorem compensated (r : Local) (u : Relaxed) : Compensated := by
  intro n h j x g b
  obtain ⟨w0,w1,v⟩ := displacement x g b
  have e0 : deg n (W0 x)=deg n x-6+5*x.b := by unfold deg;omega
  have e1 : deg n (W1 x)=deg n x-6+5*x.c := by unfold deg;omega
  have e2 : deg n (V x)=deg n x-7-5*(x.b+x.c) := by unfold deg;omega
  have y := b.2.2.2
  rw [group,Fibre.step,targets]
  by_cases p : x.b%2=1
  · rw [ite_eq_left p,badOdd h j x g b p]
    split
    · rename_i q
      rw [Fibre.step,Fibre.empty,Int.add_zero,w0Odd h j x g b p,e0]
      exact shiftW u j _ _ p q
    split
    · rename_i q
      rw [Fibre.step,Fibre.empty,Int.add_zero,w1Odd h j x g b p,e1]
      exact shiftW u j _ _ (by omega) q
    · rw [Fibre.step,Fibre.empty,Int.add_zero,vOdd h j x g b p,e2]
      exact (shiftV r j _ _ _ y (by omega)).1
  have z : x.b%2=0 := by omega
  rw [ite_eq_right p,badEven h j x g b z]
  split
  · rename_i q
    rw [Fibre.step,Fibre.empty,Int.add_zero,vEven h j x g b z,e2]
    exact (shiftV r j _ _ _ y q).2
  · rw [Fibre.step,Fibre.step,Fibre.empty,Int.add_zero,
      w0Even h j x g b z,w1Even h j x g b z,e0,e1]
    have a := r.ae j (deg n x)
    have d := ePair j (deg n x-6) x.b x.c z (by omega) (by omega)
    omega

#print axioms compensated
end OPAC.Core.Charges.Comp
