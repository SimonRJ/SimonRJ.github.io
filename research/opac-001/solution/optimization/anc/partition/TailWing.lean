import RankConclusion

/-! For the central rank drop, the normalized recurrence has an
additional consequence at positive ranks at least two. Dropping one
Durfee square pays for a full geometric series of odd step. -/
namespace OPAC.Tail.Wing
open OPAC.Durfee (atomUnique)
open OPAC.Durfee.PF

def B (d : Nat) (n : Int) : Int :=
  if 0≤n ∧ n%2=0 then Packed.restricted d (n.toNat/2) else 0

theorem bLow (d : Nat) : low (B d) := by
  intro n u;rw [B,ite_eq_right (by omega)]
theorem bPos (d : Nat) (n : Int) : 0≤B d n := by
  rw [B];split <;> omega

theorem bZero : B 0=unit := by
  funext n
  unfold B unit
  split
  · split
    · subst n;rfl
    · have p : 0<n.toNat/2 := by omega
      cases e : n.toNat/2 with
      | zero => omega
      | succ t => simp [Packed.restricted,enumP]
  · split <;> omega

theorem evenStep (d : Nat) : delta (2*(d+1)) (B (d+1))=B d := by
  funext n
  rw [delta]
  by_cases e : 0≤n ∧ n%2=0
  · rw [B,ite_eq_left e,Packed.restrictStep,B,B,ite_eq_left e]
    split <;> split <;> try omega
    rw [show (n-↑(2*(d+1):Nat)).toNat/2=n.toNat/2-(d+1) by omega];omega
  · rw [B,ite_eq_right e,B,ite_eq_right (by omega),B,ite_eq_right e];rfl

def E (d : Nat) := inv 1 (B d)

theorem eLow (d : Nat) : low (E d) := invLow _ _
theorem eStep (d : Nat) : delta 1 (E d)=B d := cancel _ (by decide) (bLow d)

theorem eMono (d : Nat) {x y : Int} (h : x≤y) : E d x≤E d y := by
  obtain ⟨k,rfl⟩ := Int.le.dest h
  induction k with
  | zero => simp
  | succ k ih =>
    have g := congrFun (eStep d) (x+↑(k+1:Nat))
    have := bPos d (x+↑(k+1:Nat))
    rw [delta,show x+↑(k+1:Nat)-↑(1:Nat)=x+k by omega] at g
    omega

theorem ePos (d : Nat) (x : Int) : 0≤E d x := by
  have g := eMono d (x:=min x (-1)) (y:=x) (by omega)
  rw [eLow _ _ (by omega)] at g
  exact g

def A (d : Nat) (n : Int) :=
  E d (n-13)+E d (n-16)+E d (n-18)+E d (n-21)

theorem aLow (d : Nat) : low (A d) := by
  intro n u
  rw [A,eLow _ _ (by omega),eLow _ _ (by omega),eLow _ _ (by omega),eLow _ _ (by omega)]
  rfl

theorem aMono (d : Nat) {x y : Int} (h : x≤y) : A d x≤A d y := by
  unfold A
  repeat' first | apply Int.add_le_add | apply eMono | omega

theorem evenE (d : Nat) : delta (2*(d+1)) (E (d+1))=E d := by
  apply atomUnique 1 (by decide) _ _ (deltaLow _ (eLow _)) (eLow _)
  change delta 1 (delta (2*(d+1)) (E (d+1)))=delta 1 (E d)
  rw [deltaSwap,eStep,eStep,evenStep]

theorem evenA (d : Nat) : delta (2*(d+1)) (A (d+1))=A d := by
  funext n
  have g (i : Int) := congrFun (evenE d) (n-i)
  have w (i : Int) : E (d+1) (n-i)-E (d+1) (n-↑(2*(d+1):Nat)-i)=E d (n-i) := by
    rw [show n-↑(2*(d+1):Nat)-i=n-i-↑(2*(d+1):Nat) by omega];exact g i
  have := w 13;have := w 16;have := w 18;have := w 21
  unfold delta A
  omega

theorem eCovers (d : Nat) (n : Int) : B (d+1) n≤E d n := by
  suffices ∀ k : Nat, ∀ z : Int, z<k → B (d+1) z≤E d z from this (n.toNat+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro z h
    rw [bLow _ _ (by omega),eLow _ _ (by omega)];omega
  | succ k ih =>
    intro z h
    have t := ih (z-↑(2*(d+1):Nat)) (by omega)
    have e := eMono d (x:=z-↑(2*(d+1):Nat)) (y:=z-1) (by omega)
    have g := congrFun (evenStep d) z
    have f := congrFun (eStep d) z
    rw [delta] at g
    rw [delta,Int.natCast_one] at f
    omega

theorem aCovers {d : Nat} (l : 6≤d) (n : Int) : B (d+1) (n-(2*d+1))≤A d n := by
  have h := eCovers d (n-(2*d+1))
  have t := eMono d (x:=n-(2*d+1)) (y:=n-13) (by omega)
  have := ePos d (n-16);have := ePos d (n-18);have := ePos d (n-21)
  unfold A;omega

#print axioms aCovers
#print axioms evenA
end OPAC.Tail.Wing
