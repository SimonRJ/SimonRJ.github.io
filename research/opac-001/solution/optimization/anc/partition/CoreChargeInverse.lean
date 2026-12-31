import CoreCharges
namespace OPAC.Core.Charges

def levels (m : Nat) (v : Vector) := fun i => base (v i + m).toNat
def reconstruct (m : Nat) (v : Vector) := decode (arrange (levels m v))

theorem levelsDesc (m : Nat) (v : Vector) : Ordered (levels m v) :=
  fun _ _ => baseDesc _

theorem levelBound (v : Vector) : ∃ m : Nat, ∀ i, i<10 → 0≤v i + m := by
  suffices g : ∀ n : Nat, ∃ m : Nat, ∀ i, i<n → 0≤v i+m from g 10
  intro n
  induction n with
  | zero => exact ⟨0,by intro i u;omega⟩
  | succ n ih =>
    obtain ⟨m,g⟩ := ih
    refine ⟨m+(v n).natAbs,?_⟩
    intro i u
    by_cases a : i=n
    · subst i;omega
    · have := g i (by omega);omega

theorem reconstructSpec {m : Nat} {v : Vector} (z : ten v=0) (b : ∀ i, i<10 → 0≤v i+m) :
    let x := reconstruct m v
    IsPart x ∧ x.length≤10*m ∧ Closed (beads x) ∧ ∀ i, i<10 → d m x i=v i := by
  have o := levelsDesc m v
  have e := arrangeDesc o
  have n : (arrange (levels m v)).length=10*m := by
    have q := total_perm (fun _ => 1) (reassemble e)
    rw [units,display,displayTotal,totalTen] at q
    simp only [units] at q
    have w : ten (fun i => ((track (arrange (levels m v)) i).length:Int)) =
        ten (fun i => v i + m) := by
      apply tenCongr
      intro i h
      simp only [arranged o i h,levels,lenBase,Int.toNat_of_nonneg (b i h)]
    rw [w] at q
    simp only [ten] at q z
    omega
  obtain ⟨v0,u,h⟩ := decodeAll e
  rw [n] at u h
  unfold reconstruct
  refine ⟨v0,u,?_,?_⟩
  · apply (closed_iff (10*m) _).mp
    rw [h]
    apply (packed e).mpr
    intro i t
    rw [arranged o i t,levels,lenBase]
  · intro i t
    rw [d,h,arranged o i t,levels,lenBase,Int.toNat_of_nonneg (b i t)]
    omega

theorem sameCharges {m : Nat} {x y : Shape}
    (v : IsPart x) (u : x.length≤10*m) (a : Closed (beads x))
    (w : IsPart y) (t : y.length≤10*m) (b : Closed (beads y))
    (e : ∀ i, i<10 → d m x i=d m y i) : x=y := by
  have f := βdesc v u
  have g := βdesc w t
  have h : βset (10*m) x = βset (10*m) y := by
    apply tracks_eq f g
    intro i r
    rw [(packed f).mp ((closed_iff ..).mpr a) i r,
      (packed g).mp ((closed_iff ..).mpr b) i r]
    have q := e i r
    unfold d at q
    congr 1;omega
  exact (decode_β v u).symm.trans ((congrArg decode h).trans (decode_β w t))

theorem d_more {m : Nat} {x : Shape} (v : IsPart x) (u : x.length≤10*m)
    (k : Nat) (i : Nat) (r : i<10) : d (m+k) x i=d m x i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,d,Nat.mul_succ]
    have y : x.length≤10*(m+k) := by omega
    have z := (decodeAll (track_ordered (βdesc v y) i r)).2.1
    rw [trackExtend v y i r,βlen (by omega)]
    unfold d at ih ⊢
    omega

theorem d_independent {m n : Nat} {x : Shape} (v : IsPart x)
    (u : x.length≤10*m) (w : x.length≤10*n) (i : Nat) (r : i<10) :
    d m x i=d n x i := by
  rw [←d_more v u n i r, Nat.add_comm m n,d_more v w m i r]

#print axioms reconstructSpec
#print axioms sameCharges
#print axioms d_independent
end OPAC.Core.Charges
