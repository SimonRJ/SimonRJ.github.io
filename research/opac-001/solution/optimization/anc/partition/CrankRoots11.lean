import CrankRoots
namespace OPAC.Crank.Op
noncomputable section

def pack11 (q : Int) (f : S) :=
  atom 5 q (atom (-5) q (atom 4 q (atom (-4) q (pack7 q f))))
def prod11 (k : Nat) (f : S) :=
  E 5 k (E (-5) k (E 4 k (E (-4) k (prod7 k f))))

theorem periodic11 (k : Nat) {f : S} {p : Int} (h : periodic p f) :
    periodic p (prod11 k f) :=
  periodicE _ _ _ (periodicE _ _ _ (periodicE _ _ _ (periodicE _ _ _ (periodic7 _ h))))

theorem low11 (k : Nat) (f : S) (h : low f) : low (prod11 k f) :=
  lowE _ _ (lowE _ _ (lowE _ _ (lowE _ _ (low7 _ _ h))))

theorem succ11 (k : Nat) (f : S) : prod11 (k+1) f=pack11 (k+1:Nat) (prod11 k f) := by
  simp only [prod11,prod7,prod5,pack11,pack7,pack5,E,←swapAtom]

set_option maxHeartbeats 20000000 in
theorem factor11 (q : Int) (f : S) (h : periodic 11 f) (n i : Int) :
    atom 1 0 (pack11 q f) n i=atom 1 0 f n i-atom 1 0 f (n-11*q) i := by
  have r0 (x : Int) : f x (i- 6)=f x (i- -5) := by rw [show i- 6=i- -5-11 by omega,h]
  have r1 (x : Int) : f x (i- 7)=f x (i- -4) := by rw [show i- 7=i- -4-11 by omega,h]
  have r2 (x : Int) : f x (i- 8)=f x (i- -3) := by rw [show i- 8=i- -3-11 by omega,h]
  have r3 (x : Int) : f x (i- 9)=f x (i- -2) := by rw [show i- 9=i- -2-11 by omega,h]
  have r4 (x : Int) : f x (i- 10)=f x (i- -1) := by rw [show i- 10=i- -1-11 by omega,h]
  have r5 (x : Int) : f x (i- 11)=f x (i) := by rw [show i- 11=i-11 by omega,h]
  have r6 (x : Int) : f x (i- 12)=f x (i- 1) := by rw [show i- 12=i- 1-11 by omega,h]
  have r7 (x : Int) : f x (i- 13)=f x (i- 2) := by rw [show i- 13=i- 2-11 by omega,h]
  have r8 (x : Int) : f x (i- 14)=f x (i- 3) := by rw [show i- 14=i- 3-11 by omega,h]
  have r9 (x : Int) : f x (i- 15)=f x (i- 4) := by rw [show i- 15=i- 4-11 by omega,h]
  have r10 (x : Int) : f x (i- 16)=f x (i- 5) := by rw [show i- 16=i- 5-11 by omega,h]
  have r11 (x : Int) : f x (i- -6)=f x (i- 5) := by rw [show i- 5=i- -6-11 by omega,h]
  have r12 (x : Int) : f x (i- -7)=f x (i- 4) := by rw [show i- 4=i- -7-11 by omega,h]
  have r13 (x : Int) : f x (i- -8)=f x (i- 3) := by rw [show i- 3=i- -8-11 by omega,h]
  have r14 (x : Int) : f x (i- -9)=f x (i- 2) := by rw [show i- 2=i- -9-11 by omega,h]
  have r15 (x : Int) : f x (i- -10)=f x (i- 1) := by rw [show i- 1=i- -10-11 by omega,h]
  have r16 (x : Int) : f x (i- -11)=f x (i) := by
    have t := h x (i- -11)
    rw [show i- -11-11=i by omega] at t;exact t.symm
  have r17 (x : Int) : f x (i- -12)=f x (i- -1) := by rw [show i- -1=i- -12-11 by omega,h]
  have r18 (x : Int) : f x (i- -13)=f x (i- -2) := by rw [show i- -2=i- -13-11 by omega,h]
  have r19 (x : Int) : f x (i- -14)=f x (i- -3) := by rw [show i- -3=i- -14-11 by omega,h]
  have r20 (x : Int) : f x (i- -15)=f x (i- -4) := by rw [show i- -4=i- -15-11 by omega,h]
  simp only [pack11,pack7,pack5,atom,Int.sub_zero,Int.sub_sub,Int.reduceAdd,
    Int.reduceNeg,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20]
  rw [show 11*q=q+q+q+q+q+q+q+q+q+q+q by omega]
  omega

theorem clear11 (k : Nat) (f : S) (l : low f) (t : periodic 11 f)
    (z : ∀ n : Int, n≤k → n%11=6 → ∀ i, atom 1 0 (prod11 k f) n i=0) :
    ∀ n : Int, n≤k → n%11=6 → ∀ i, atom 1 0 f n i=0 :=
  clear 11 6 (by decide) prod11 (fun _ => rfl)
    (by intro j f t n i;rw [succ11,factor11 _ _ (periodic11 _ t)]) low11 k f l t z

#print axioms factor11
#print axioms clear11
end
end OPAC.Crank.Op
