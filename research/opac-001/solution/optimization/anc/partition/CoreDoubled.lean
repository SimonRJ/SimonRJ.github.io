import CrankUniform
/-!
Parity-refined ordinary crank distribution at 5n+4. The operator
D z k is E z k with q replaced by q². We clear the corresponding
five factors on each residue class of the q-degree modulo five.
-/
namespace OPAC.Crank.Op
noncomputable section
def D (z : Int) : Nat → S → S
| 0,f => f
| k+1,f => atom z (2*(k+1:Nat)) (D z k f)

theorem Dlow (z : Int) (k : Nat) {f : S} (h : low f) : low (D z k f) := by
  induction k with
  | zero => exact h
  | succ k ih => exact lowAtom _ _ (by omega) ih

theorem Dperiod (z : Int) (k : Nat) {f : S} (h : periodic 5 f) : periodic 5 (D z k f) := by
  induction k with
  | zero => exact h
  | succ k ih => exact periodicAtom _ _ _ ih

theorem Dswap (a q z : Int) (k : Nat) (f : S) :
    atom a q (D z k f)=D z k (atom a q f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D,D,atomSwap,ih]

theorem DEswap (z a : Int) (k t : Nat) (f : S) :
    D z k (E a t f) = E a t (D z k f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D,D,ih,swapAtom]

theorem agree.doubled {k : Nat} {f g : S} (h : agree k f g) (z : Int) (t : Nat) :
    agree k (D z t f) (D z t g) := by
  induction t with
  | zero => exact h
  | succ j ih => exact ih.atom _ _ (by omega)

def allD (k : Nat) (f : S) := D 0 k (D 2 k (D (-2) k (D 1 k (D (-1) k f))))

theorem allDsucc (k : Nat) (f : S) : allD (k+1) f=pack5 (2*(k+1:Nat)) (allD k f) := by
  simp only [allD,pack5,D,←Dswap]

theorem allDlow (k : Nat) {f : S} (h : low f) : low (allD k f) :=
  Dlow _ _ (Dlow _ _ (Dlow _ _ (Dlow _ _ (Dlow _ _ h))))

theorem allDperiod (k : Nat) {f : S} (h : periodic 5 f) : periodic 5 (allD k f) :=
  Dperiod _ _ (Dperiod _ _ (Dperiod _ _ (Dperiod _ _ (Dperiod _ _ h))))

theorem clearD (k : Nat) (f : S) (h : low f) (t : periodic 5 f)
    (z : ∀ n : Int, n≤k → n%5=4 → ∀ i, atom 1 0 (allD k f) n i=0) :
    ∀ n : Int, n≤k → n%5=4 → ∀ i, atom 1 0 f n i=0 := by
  suffices step : ∀ j : Nat,
      (∀ n : Int, n≤k → n%5=4 → ∀ i, atom 1 0 (allD j f) n i=0) →
      ∀ n : Int, n≤k → n%5=4 → ∀ i, atom 1 0 f n i=0 from step k z
  intro j
  induction j with
  | zero => exact id
  | succ j ih =>
    intro g
    apply ih
    have b (d : Nat) : ∀ n : Int, n<d → n≤k → n%5=4 → ∀ i, atom 1 0 (allD j f) n i=0 := by
      induction d with
      | zero => exact fun n hn _ _ i => lowAtom _ _ (by omega) (allDlow j h) n hn i
      | succ d ig =>
        intro n r u v i
        have w := g n u v i
        rw [allDsucc,factor5 _ _ (allDperiod j t),
          ig (n-5*(2*(j+1:Nat))) (by omega) (by omega) (by omega)] at w
        omega
    exact fun n => b (n.toNat+1) n (by omega)

def slice (r : Int) (f : S) : S := fun n i => f (2*n+r) i

theorem sliceD (r z : Int) (k : Nat) (f : S) :
    slice r (D z k f) = E z k (slice r f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [D,E,←ih]
    funext n i
    simp only [slice,atom,show 2*n+r-2*(k+1:Nat)=2*(n-(k+1:Nat))+r by omega]

theorem inner5 (k : Nat) (f : S) (hf : low f) (hp : periodic 5 f)
    (h0 : ∀ n : Int, n≠0 → ∀ i, f n i=0) (n : Int) (le : n≤k)
    (r : n%5=2 ∨ n%5=4) (i : Int) :
    K 1 k f n i = K 1 k f n (i-1) := by
  apply difference k hf hp le 1 (by decide)
  intro t e a b
  have z := tri5 t
  have w := h0 (n-tri t) (by omega)
  rw [w,w]

theorem doubledSupport (k : Nat) (f : S) (hf : low f) (hp : periodic 5 f)
    (h0 : ∀ n : Int, n≠0 → ∀ i, f n i=0) (n : Int) (le : n≤k)
    (r : n%5=4) (i : Int) :
    D 0 k (D 1 k (D (-1) k (K 1 k f))) n i =
    D 0 k (D 1 k (D (-1) k (K 1 k f))) n (i-1) := by
  have l : low (K 1 k f) := lowE _ _ (lowE _ _ (lowE _ _ hf))
  have p : periodic 5 (K 1 k f) := periodicE _ _ _ (periodicE _ _ _ (periodicE _ _ _ hp))
  have s : low (slice (n%2) (K 1 k f)) := fun m hm => l _ (by omega)
  have y : periodic 5 (slice (n%2) (K 1 k f)) := fun _ => p _
  have a : K 1 k (slice (n%2) (K 1 k f)) (n/2) i =
      K 1 k (slice (n%2) (K 1 k f)) (n/2) (i-1) := by
    apply difference k s y (by omega) 1 (by decide)
    intro t e a b
    have z := tri5 t
    have pos := (triangleBounds t).1
    have tr : Lattice.T t=2*tri t := productEven t
    have w := inner5 k f hf hp h0 (2*(n/2-tri t)+n%2) (by omega) (by omega)
    exact congrRow (p:=1) (g:=K 1 k f (2*(n/2-tri t)+n%2)) (fun x => (w x).symm) a b (by omega)
  unfold K at a
  rw [←sliceD,←sliceD,←sliceD,slice,slice,show 2*(n/2)+n%2=n by omega] at a
  exact a
#print axioms doubledSupport
end
end OPAC.Crank.Op
