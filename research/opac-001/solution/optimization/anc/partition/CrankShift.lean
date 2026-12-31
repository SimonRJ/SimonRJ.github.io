import CrankSeries
/-! The substitution z ↦ zq at finite depth. The two restrictions
n ≤ k and n−i ≤ k are kept throughout cancellation of Euler factors.
The residue modulus zero in Op.C means exact integer weight. -/
namespace OPAC.Crank.Op
open Fibre
noncomputable section

def tilt (f : S) : S := fun n i => f (n-i) i
def both (k : Nat) (f g : S) :=
  ∀ n i : Int, n≤k → n-i≤k → f n i=g n i

theorem tiltAtom (q z : Int) (f : S) :
    tilt (atom z q f)=atom z (q+z) (tilt f) := by
  funext n i
  simp only [tilt,atom,show n-(q+z)-(i-z)=n-i-q by omega]

theorem tiltPos (k : Nat) (f : S) :
    atom 1 1 (tilt (E 1 k f))=atom 1 (k+1:Nat) (E 1 k (tilt f)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [E,tiltAtom,atomSwap,ih,←Int.natCast_succ,E]

theorem tiltNeg (k : Nat) (f : S) :
    atom (-1) k (tilt (E (-1) k f))=atom (-1) 0 (E (-1) k (tilt f)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [E,tiltAtom,show ((k+1:Nat):Int)+ -1=k by omega,ih,atomSwap,E]

theorem tiltZero (k : Nat) : tilt (E 0 k (root 0))=E 0 k (root 0) := by
  induction k with
  | zero =>
    funext n i
    by_cases t : i=0
    · subst i;simp [tilt,E]
    · simp [tilt,E,root,base,ind,t]
  | succ k ih => rw [E,tiltAtom,Int.add_zero,ih]

theorem tiltLow (k : Nat) : low (tilt (C 0 k)) := by
  have u (n i : Int) (h : n+i<0) : B 0 k 1 k n i=0 := by
    unfold B
    rw [byTerms _ (g:=fun _ => 0) (by
      intro j _
      by_cases e : n<j
      · rw [lowW _ _ _ (n-1*j) (by omega)]
      unfold W
      split
      · rfl
      rw [byTerms _ (g:=fun _ => 0) (by
        intro x _
        unfold count base
        apply no;rw [Int.emod_zero];omega),totalConst,Int.mul_zero]),totalConst,Int.mul_zero]
  intro n hn i
  rw [tilt,C,atom,u _ _ (by omega),u _ _ (by omega),Int.sub_zero]

theorem undoAtom {k : Nat} {f g : S} (z q : Int) (pq : 0<q) (l : z≤q)
    (hf : low f) (hg : low g) (e : both k (atom z q f) (atom z q g)) :
    both k f g := by
  have t (b : Nat) : ∀ n i : Int, n<b → n≤k → n-i≤k → f n i=g n i := by
    induction b with
    | zero => intro n i a _ _;rw [hf _ (by omega),hg _ (by omega)]
    | succ b ih =>
      intro n i a c d
      have u := e n i c d
      rw [atom,atom,ih (n-q) (i-z) (by omega) (by omega) (by omega)] at u
      omega
  intro n i l u
  exact t (n.toNat+1) n i (by omega) l u

theorem undoE {k : Nat} {f g : S} (z : Int) (l : z≤1) (hf : low f) (hg : low g)
    (j : Nat) (e : both k (E z j f) (E z j g)) : both k f g := by
  induction j with
  | zero => exact e
  | succ j ih =>
    apply ih
    exact undoAtom z (j+1:Nat) (by omega) (by omega) (lowE _ _ hf) (lowE _ _ hg) e

theorem bothAtom {k : Nat} {f g : S} (e : both k f g)
    (z q : Int) (h : 0≤q) (l : z≤q) : both k (atom z q f) (atom z q g) := by
  intro n i a b
  rw [atom,atom,e n i a b,e _ _ (by omega) (by omega)]

theorem shifted (k : Nat) :
    both k (atom 1 1 (C 0 (k+1))) (atom (-1) 0 (tilt (C 0 (k+1)))) := by
  let t := k+1
  let Z := E 0 t (root 0)
  let f := C 0 t
  let L (g : S) := E 1 t (E (-1) t g)
  have a : low f := lowAtom _ _ (by decide) (Blow _ _ _ (by decide) _)
  have b : low (tilt f) := tiltLow t
  have c : low Z := lowE _ _ (by intro n hn i;rw [root,ite_eq_right (by omega)])
  have d : low (L (tilt f)) := lowE _ _ (lowE _ _ b)
  have e : both k (L f) Z := fun n i h _ => generating 0 t n (by unfold t;omega) i
  have r : both k (tilt (L f)) Z := by
    intro n i _ h
    change L f (n-i) i=E 0 t (root 0) n i
    rw [←tiltZero t]
    exact generating 0 t (n-i) (by unfold t;omega) i
  have i1 := lowAtom 1 1 (by decide) a
  have i2 := lowAtom (-1) 0 (by decide) b
  apply undoE 1 (by decide) i1 i2 t
  apply undoE (-1) (by decide) (lowE _ _ i1) (lowE _ _ i2) t
  rw [swapE (-1) 1,swapE (-1) 1,←swapAtom,←swapAtom,←swapAtom,←swapAtom]
  have q := bothAtom (bothAtom r 1 1 (by decide) (by decide)) (-1) t (by omega) (by omega)
  have z : atom (-1) t (atom 1 1 (tilt (L f)))=
      atom 1 (t+1:Nat) (atom (-1) 0 (L (tilt f))) := by
    unfold L
    rw [tiltPos,atomSwap (-1),swapAtom (-1),tiltNeg,←swapAtom]
  rw [z] at q
  intro n i g h
  have y := q n i g h
  have l := lowAtom (-1) 0 (by decide) d
  have u := lowAtom 1 1 (by decide) c
  have off {a : S} (ha : low a) (v w : Int) (c : n<w) : atom v w a n i=a n i := by
    rw [atom,ha (n-w) (by omega),Int.sub_zero]
  rw [off l _ _ (by unfold t;omega),off u _ _ (by unfold t;omega)] at y
  exact ((bothAtom e 1 1 (by decide) (by decide)) n i g h).trans y.symm

theorem coefficientStep (k : Nat) (n m : Int) (l : n≤k) (r : 1≤m) :
    let f := C 0 (k+1)
    f n m = f (n-1) (m-1)+f (n-m) m-f (n-m-1) (m+1) := by
  have t := shifted k n m l (by omega)
  simp only [atom,tilt,Int.sub_zero,show m- -1=m+1 by omega,show n-(m+1)=n-m-1 by omega] at t
  dsimp only;omega
#print axioms coefficientStep
end
end OPAC.Crank.Op
