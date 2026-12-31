import TailWingBase

/-! Comparison of the elementary period-four model and the normalized
fifth-square series at the two desired ranks. -/
namespace OPAC.Tail.Wing
open OPAC.Durfee
open OPAC.Durfee.Start (sum5 floor5 envelopes c5 form identify)

set_option maxHeartbeats 5000000 in
theorem initialCheck : ∀ n ∈ List.range 124,
    1440*model n ≤ form 2 n ∧ 1440*model n ≤ form 3 n := by decide +kernel

theorem later (t m : Int) (p : 0≤m) (u : m≤3) (h : 120≤t) :
    1440*59 ≤ sum5 t m := by
  have z := (envelopes t (by omega)).1
  have e := (envelopes (t-m) (by omega)).2.1
  have k := (envelopes (t-2*m) (by omega)).2.2.1
  have q := (envelopes (t-3*m) (by omega)).2.2.2.1
  have s := (envelopes (t-4*m) (by omega)).2.2.2.2
  have v := c5 m (t-4*m) p (by omega)
  rw [show 4*m+(t-4*m)=t by omega,show 3*m+(t-4*m)=t-m by omega,
    show 2*m+(t-4*m)=t-2*m by omega,show m+(t-4*m)=t-3*m by omega] at v
  have l : 1440*59≤floor5 t := by
    have := Start.square (t-120)
    unfold floor5;grind
  unfold sum5
  omega

theorem modelBound {m : Nat} (v : m=2 ∨ m=3) (n : Int) :
    model n≤TZ 5 m n := by
  have g : 1440*model n≤form m n := by
    by_cases p : n<0
    · rw [modelLow n p,Start.lowForm m n p];omega
    by_cases a : n<124
    · have z := initialCheck n.toNat (List.mem_range.mpr (by omega))
      rw [Int.toNat_of_nonneg (by omega)] at z
      rcases v with rfl|rfl
      · exact z.1
      · exact z.2
    have z := later (n-m) m (by omega) (by omega) (by omega)
    have s : sum5 (n-m) m=form m n := by
      unfold sum5 form
      rw [show n-m-m=n-2*m by omega,show n-m-2*m=n-3*m by omega,
        show n-m-3*m=n-4*m by omega,show n-m-4*m=n-5*m by omega]
    rw [s] at z
    rw [model,ite_eq_right p,ite_eq_right (by omega)]
    split <;> try split
    all_goals omega
  rw [identify PF.T5] at g
  dsimp only at g
  omega

theorem start {m : Nat} (v : m=2 ∨ m=3) : ∀ n, A 6 n≤DZ 6 m n := by
  apply stripFactors 6 6 _ _ (aLow _) (lowD _ _)
  intro n
  change rho 6 (A 6) n≤CZ 6 m n
  rw [modelTrue]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have u := modelBound v n
  change model n ≤ TZ 5 (i+1) n at u
  have z := allT (Start.synthesis PF.T5) 5 (by decide)
  have r := stepC 5 z i (n-(↑(5:Nat)+1:Int))
  have h := z.1 (i+1) (n-(↑(5:Nat)+1:Int))
  unfold lower at r h
  rw [lateral]
  split at r <;> repeat' first | split at r | split at h | omega

theorem covers {m d : Nat} (v : m=2 ∨ m=3) (lo : 6≤d) (N : Nat) :
    B (d+1) ((N:Int)-↑((d+1)*(d+1):Nat))≤rankTerm N m d := by
  rw [show (N:Int)-↑((d+1)*(d+1):Nat)=N-↑(d*d:Nat)-(2*d+1) by
    rw [Nat.succ_mul,Nat.mul_succ];omega]
  exact Int.le_trans (aCovers lo _) (stepAll (by omega) (start v) lo _)

#print axioms modelBound
#print axioms covers
end OPAC.Tail.Wing
