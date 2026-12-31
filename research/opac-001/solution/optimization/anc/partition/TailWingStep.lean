import TailWing

/-! Remove the common factors of the two normalized square sizes.
All the factors that are divided out have nonnegative inverses. -/
namespace OPAC.Tail.Wing
open OPAC.Durfee
open OPAC.Durfee.PF (low)

theorem stripFactor {a : Nat} (p : 0<a) (f g : QSeq) (u : low f) (v : low g)
    (h : ∀ n, atomQ a f n ≤ atomQ a g n) : ∀ n, f n≤g n := by
  intro n
  suffices ∀ k : Nat, ∀ z : Int, z<k → f z≤g z from this (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero => intro z b;rw [u z (by omega),v z (by omega)];omega
  | succ k ih =>
    intro z b
    have t := ih (z-a) (by omega)
    have := h z
    unfold atomQ at this
    omega

theorem stripFactors (a k : Nat) (f g : QSeq) (u : low f) (v : low g)
    (h : ∀ n, factorsQ a k f n≤factorsQ a k g n) : ∀ n, f n≤g n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact ih (stripFactor (a:=a+k+1) (by omega) _ _ (factorsLow a k _ u)
      (factorsLow a k _ v) h)

theorem shifted {d m : Nat} (lo : 6≤d) (hi : 2≤m) (n : Int) :
    DZ d m n ≤ atomQ (2*d+1) (DZ (d+1) m) n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have base := Start.synthesis PF.T5
  have s := allT base j (by omega)
  have z := allT base (j+1) (by omega)
  have u (t : Int) : CZ (j+1) (i+1) t≤TZ (j+1) (i+1) t := stepT j s _ t
  have v (t : Int) : 0≤CZ (j+1+1) i t := by
    have g := stepC (j+1) z i t
    unfold lower at g
    split at g <;> try split at g
    all_goals omega
  let L := DZ (j+1) (i+1)
  let R := atomQ (2*(j+1)+1) (DZ (j+1+1) (i+1))
  have lL : low L := lowD _ _
  have lR : low R := PF.deltaLow _ (lowD _ _)
  have common (f : QSeq) (t : Int) :
      atomQ (2*(j+1)+2) (factorsQ (j+1+1) j f) t =
      rho (j+1) f t+rho (j+1) f (t-(↑(j+1:Nat)+1)) := by
    unfold rho
    rw [factorFront]
    simp only [atomQ]
    rw [show t-(↑(j+1:Nat)+1)-↑(j+1+1:Nat)=t-↑(2*(j+1)+2:Nat) by omega,
        show t-↑(j+1+1:Nat)=t-(↑(j+1:Nat)+1) by omega]
    omega
  have move (a k w : Nat) (f : QSeq) :
      factorsQ a k (atomQ w f)=atomQ w (factorsQ a k f) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [factorsQ,factorsQ,ih,atomSwap]
  apply stripFactors (j+1+1) j L R lL lR _ n
  apply stripFactor (a:=2*(j+1)+2) (by omega) _ _ (factorsLow _ _ _ lL) (factorsLow _ _ _ lR)
  intro t
  rw [common,common]
  have e : rho (j+1) R t+rho (j+1) R (t-(↑(j+1:Nat)+1))=CZ (j+1+1) (i+1) t := by
    rw [CZ,rhoNext _ _ (lowD _ _)]
    unfold R rho
    rw [move]
  rw [e,lateral]
  exact Int.le_trans (Int.add_le_add (u t) (u _)) (by
    have := v (t-(↑(j+1:Nat)+1))
    omega)

theorem stepAll {m : Nat} (hi : 2≤m) (start : ∀ n, A 6 n≤DZ 6 m n)
    {d : Nat} (lo : 6≤d) : ∀ n, A d n≤DZ d m n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction j with
  | zero => exact start
  | succ j ih =>
    let d := 6+j
    change ∀ n,A (d+1) n≤DZ (d+1) m n
    apply stripFactor (a:=2*d+1) (by omega) _ _ (aLow _) (lowD _ _)
    intro n
    have a := shifted (d:=d) (by unfold d;omega) hi n
    have t := congrFun (evenA d) n
    have e := aMono (d+1) (x:=n-↑(2*(d+1):Nat)) (y:=n-↑(2*d+1:Nat)) (by omega)
    apply Int.le_trans _ (Int.le_trans (ih (by omega) n) a)
    change A (d+1) n-A (d+1) (n-↑(2*d+1:Nat))≤A d n
    rw [PF.delta] at t
    omega

#print axioms shifted
#print axioms stepAll
end OPAC.Tail.Wing
