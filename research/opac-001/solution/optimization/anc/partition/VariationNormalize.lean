import VariationDurfee

/-! Positive recurrences for the normalized first differences.
The two new factors at the top cancel one at the bottom of rho. -/
namespace OPAC.Durfee

theorem atomSwap (a b : Nat) (f : QSeq) :
    atomQ a (atomQ b f)=atomQ b (atomQ a f) := by
  funext n
  simp only [atomQ,show n-a-b=n-b-a by omega]
  omega

theorem factorFront (a k : Nat) (f : QSeq) :
    factorsQ a (k+1) f=atomQ (a+1) (factorsQ (a+1) k f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [factorsQ,ih,atomSwap,factorsQ,show a+1+k+1=a+(k+1)+1 by omega]

theorem atomUnique (a : Nat) (pos : 0<a) (f g : QSeq)
    (l : ∀ i,i<0 → f i=0) (r : ∀ i,i<0 → g i=0)
    (t : atomQ a f=atomQ a g) : f=g := by
  suffices ∀ k : Nat, ∀ i : Int, i<k → f i=g i by
    exact funext fun i => this (i.toNat+1) i (by omega)
  intro k
  induction k with
  | zero => intro i u;rw [l i (by omega),r i (by omega)]
  | succ k ih =>
    intro i u
    have v := congrFun t i
    simp only [atomQ] at v
    have := ih (i-a) (by omega)
    omega

theorem rhoNext (d : Nat) (f : QSeq) (l : ∀ i,i<0 → f i=0) (n : Int) :
    rho (d+1) f n = atomQ (2*d+1) (rho d f) n+
      atomQ (2*d+1) (rho d f) (n-(d+1:Int)) := by
  let g := atomQ (2*d+1) (rho d f)
  have h : ∀ i, i<0 → g i=0 := by
    intro i u
    unfold g atomQ rho
    rw [factorsLow _ _ _ l i u,factorsLow _ _ _ l _ (by omega)];rfl
  have e : rho (d+1) f=(fun n => g n+g (n-(d+1:Int))) := by
    apply atomUnique (d+1) (by omega) _ _ (factorsLow _ _ _ l)
    · intro i u;rw [h _ u,h _ (by omega)];rfl
    · change atomQ (d+1) (factorsQ (d+1) (d+1) f)=_
      rw [←factorFront,factorsQ,factorsQ,show d+(d+1)+1=2*d+2 by omega,
          show d+d+1=2*d+1 by omega]
      change atomQ (2*d+2) g=_
      funext j
      simp only [atomQ,show j-(↑(d+1:Nat):Int)-(d+1:Int)=j-((2*d+2:Nat):Int) by omega]
      rw [show (↑(d+1:Nat):Int)=d+1 by omega]
      omega
  exact congrFun e n

def subPrev (d : Nat) (U : GZ) (m : Nat) (n : Int) :=
  U m n-previous U m (n-(d+1:Int))

theorem shiftedD (a k d m : Nat) (n : Int) :
    let U : GZ := fun i => factorsQ a k (DZ (d+1) i)
    subPrev d U m n-subPrev d U (m+1) (n-(d+1:Int))=factorsQ a k (DZ d m) n := by
  induction k generalizing n with
  | zero =>
    simp only [subPrev,previous,factorsQ,Nat.succ_ne_zero,
      ↓reduceIte,Nat.add_sub_cancel]
    rw [recD d m n,show n-(d+1:Int)-(d+1:Int)=n-2*(d+1:Int) by omega]
    omega
  | succ k ih =>
    have x := ih n
    have y := ih (n-↑(a+k+1:Nat))
    simp only [subPrev,previous,factorsQ,atomQ,Nat.succ_ne_zero,
      ↓reduceIte,Nat.add_sub_cancel] at x y ⊢
    rw [show n-↑(a+k+1:Nat)-(d+1:Int)=n-(d+1:Int)-↑(a+k+1:Nat) by omega,
      show n-(d+1:Int)-↑(a+k+1:Nat)-(d+1:Int)=
        n-(d+1:Int)-(d+1:Int)-↑(a+k+1:Nat) by omega] at y
    split <;> split at x <;> split at y <;> omega

theorem normalize (d m : Nat) (n : Int) :
    subPrev d (CZ (d+1)) m n=TZ d m n+TZ d m (n-(d+1:Int)) := by
  suffices ∀ k : Nat, ∀ (j : Nat) (i : Int), i<k →
      subPrev d (CZ (d+1)) j i=TZ d j i+TZ d j (i-(d+1:Int)) by
    exact this (n.toNat+1) m n (by omega)
  intro k
  induction k with
  | zero =>
    intro j i b
    unfold subPrev previous
    rw [lowC _ _ i (by omega),lowC _ _ _ (by omega),lowC _ _ _ (by omega),
      lowT _ _ i (by omega),lowT _ _ _ (by omega)]
    split <;> omega
  | succ k ih =>
    intro j i b
    have x : subPrev d (CZ (d+1)) j i-subPrev d (CZ (d+1)) (j+1) (i-(d+1:Int))=
        rho (d+1) (DZ d j) i := shiftedD _ _ _ _ _
    rw [rhoNext d _ (lowD d j),ih (j+1) (i-(d+1:Int)) (by omega)] at x
    have y := recT d j i
    have z := recT d j (i-(d+1:Int))
    simp only [CZ,atomQ,Int.natCast_add,Int.natCast_mul,Int.natCast_one,
      show ((2:Nat):Int)=2 from rfl] at x y z
    omega

theorem central (d : Nat) (n : Int) : CZ (d+1) 0 n=TZ d 0 n := by
  suffices ∀ k : Nat, ∀ i : Int,i<k → CZ (d+1) 0 i=TZ d 0 i by
    exact this (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero => intro i b;rw [lowC _ _ _ (by omega),lowT _ _ _ (by omega)]
  | succ k ih =>
    intro i b
    have t := normalize d 0 i
    simp only [subPrev,previous,↓reduceIte] at t
    have := ih (i-(d+1:Int)) (by omega)
    omega

theorem lateral (d m : Nat) (n : Int) :
    CZ (d+1) (m+1) n=CZ (d+1) m (n-(d+1:Int))+
      TZ d (m+1) n+TZ d (m+1) (n-(d+1:Int)) := by
  have v := normalize d (m+1) n
  simp only [subPrev,previous,Nat.succ_ne_zero,↓reduceIte,
    Nat.add_sub_cancel] at v
  omega

#print axioms normalize
#print axioms central
#print axioms lateral
end OPAC.Durfee
