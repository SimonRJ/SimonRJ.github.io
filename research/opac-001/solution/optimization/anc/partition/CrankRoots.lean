import CrankBinomial
namespace OPAC.Crank.Op
noncomputable section

def pack5 (q : Int) (f : S) :=
  atom 0 q (atom 2 q (atom (-2) q (atom 1 q (atom (-1) q f))))
def pack7 (q : Int) (f : S) := atom 3 q (atom (-3) q (pack5 q f))

theorem factor5 (q : Int) (f : S) (h : periodic 5 f) (n i : Int) :
    atom 1 0 (pack5 q f) n i=atom 1 0 f n i-atom 1 0 f (n-5*q) i := by
  have a (x : Int) : f x (i-3)=f x (i- -2) := by rw [show i-3=i- -2-5 by omega,h]
  have b (x : Int) : f x (i-4)=f x (i- -1) := by rw [show i-4=i- -1-5 by omega,h]
  have c (x : Int) : f x (i- -3)=f x (i-2) := by rw [show i-2=i- -3-5 by omega,h]
  simp only [pack5,atom,Int.sub_zero,Int.sub_sub,Int.reduceAdd,
    Int.reduceNeg,a,b,c]
  rw [show 5*q=q+q+q+q+q by omega]
  omega

set_option maxHeartbeats 1000000 in
theorem factor7 (q : Int) (f : S) (h : periodic 7 f) (n i : Int) :
    atom 1 0 (pack7 q f) n i=atom 1 0 f n i-atom 1 0 f (n-7*q) i := by
  have a (x : Int) : f x (i-4)=f x (i- -3) := by rw [show i-4=i- -3-7 by omega,h]
  have b (x : Int) : f x (i-5)=f x (i- -2) := by rw [show i-5=i- -2-7 by omega,h]
  have c (x : Int) : f x (i-6)=f x (i- -1) := by rw [show i-6=i- -1-7 by omega,h]
  have d (x : Int) : f x (i-7)=f x i := h _ _
  have e (x : Int) : f x (i- -4)=f x (i-3) := by rw [show i-3=i- -4-7 by omega,h]
  have g (x : Int) : f x (i- -5)=f x (i-2) := by rw [show i-2=i- -5-7 by omega,h]
  have j (x : Int) : f x (i- -6)=f x (i-1) := by rw [show i-1=i- -6-7 by omega,h]
  simp only [pack7,pack5,atom,Int.sub_zero,Int.sub_sub,Int.reduceAdd,
    Int.reduceNeg,a,b,c,d,e,g,j]
  rw [show 7*q=q+q+q+q+q+q+q by omega]
  omega

def prod5 (k : Nat) (f : S) := E 0 k (E 2 k (E (-2) k (E 1 k (E (-1) k f))))
def prod7 (k : Nat) (f : S) := E 3 k (E (-3) k (prod5 k f))

theorem periodic5 (k : Nat) {f : S} {p : Int} (h : periodic p f) : periodic p (prod5 k f) :=
  periodicE _ _ _ (periodicE _ _ _ (periodicE _ _ _ (periodicE _ _ _ (periodicE _ _ _ h))))
theorem periodic7 (k : Nat) {f : S} {p : Int} (h : periodic p f) : periodic p (prod7 k f) :=
  periodicE _ _ _ (periodicE _ _ _ (periodic5 _ h))

theorem succ5 (k : Nat) (f : S) : prod5 (k+1) f=pack5 (k+1:Nat) (prod5 k f) := by
  simp only [prod5,pack5,E,←swapAtom]
theorem succ7 (k : Nat) (f : S) : prod7 (k+1) f=pack7 (k+1:Nat) (prod7 k f) := by
  simp only [prod7,prod5,pack7,pack5,E,←swapAtom]

theorem clear (p r : Int) (pos : 0<p) (Q : Nat → S → S) (start : ∀ f, Q 0 f=f)
    (eq : ∀ j f, periodic p f → ∀ n i,
      atom 1 0 (Q (j+1) f) n i=atom 1 0 (Q j f) n i-atom 1 0 (Q j f) (n-p*(j+1:Nat)) i)
    (lo : ∀ j f, low f → low (Q j f)) (k : Nat) (f : S) (l : low f) (t : periodic p f)
    (zero : ∀ n : Int, n≤k → n%p=r → ∀ i, atom 1 0 (Q k f) n i=0) :
    ∀ n : Int, n≤k → n%p=r → ∀ i, atom 1 0 f n i=0 := by
  suffices g : ∀ j : Nat,
      (∀ n : Int, n≤k → n%p=r → ∀ i, atom 1 0 (Q j f) n i=0) →
      ∀ n : Int, n≤k → n%p=r → ∀ i, atom 1 0 f n i=0 from g k zero
  intro j
  induction j with
  | zero => rw [start];exact id
  | succ j ih =>
    intro h
    apply ih
    have a : 0<p*(j+1:Nat) := Int.mul_pos pos (by omega)
    have g (d : Nat) : ∀ n : Int, n<d → n≤k → n%p=r → ∀ i, atom 1 0 (Q j f) n i=0 := by
      induction d with
      | zero => exact fun n hn _ _ i => lowAtom _ _ (by omega) (lo j f l) n hn i
      | succ d ig =>
        intro n b m y i
        have e := h n m y i
        rw [eq j f t,ig (n-p*(j+1:Nat)) (by omega) (by omega) (by
          rw [Int.sub_emod,Int.mul_emod_right];simpa only [Int.sub_zero,Int.emod_emod] using y)] at e
        omega
    exact fun n => g (n.toNat+1) n (by omega)

theorem low5 (k : Nat) (f : S) (h : low f) : low (prod5 k f) :=
  lowE _ _ (lowE _ _ (lowE _ _ (lowE _ _ (lowE _ _ h))))
theorem low7 (k : Nat) (f : S) (h : low f) : low (prod7 k f) :=
  lowE _ _ (lowE _ _ (low5 _ _ h))

theorem clear5 (k : Nat) (f : S) (l : low f) (t : periodic 5 f)
    (z : ∀ n : Int, n≤k → n%5=4 → ∀ i, atom 1 0 (prod5 k f) n i=0) :
    ∀ n : Int, n≤k → n%5=4 → ∀ i, atom 1 0 f n i=0 := clear 5 4 (by decide) prod5 (fun _ => rfl)
  (by intro j f t n i;rw [succ5,factor5 _ _ (periodic5 _ t)]) low5 k f l t z
theorem clear7 (k : Nat) (f : S) (l : low f) (t : periodic 7 f)
    (z : ∀ n : Int, n≤k → n%7=5 → ∀ i, atom 1 0 (prod7 k f) n i=0) :
    ∀ n : Int, n≤k → n%7=5 → ∀ i, atom 1 0 f n i=0 := clear 7 5 (by decide) prod7 (fun _ => rfl)
  (by intro j f t n i;rw [succ7,factor7 _ _ (periodic7 _ t)]) low7 k f l t z

#print axioms clear5
#print axioms clear7
end
end OPAC.Crank.Op
