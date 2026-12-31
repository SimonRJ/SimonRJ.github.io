import CensusMatch
namespace OPAC.Engine
open OPAC.Fibre OPAC.Variation.Perm OPAC.Variation
variable {C T : Int → Int} {N M s t : Nat}

theorem adjacentBound (a : Census C N s) (b : Census T M t) (u i : Int)
    (v : u≤C 0+T 0) (j : Int) (e : j=i-1 ∨ j=i+1) :
    defect (OPAC.Variation.Perm.combine C T) u i ≤ max 0 (T i-T j) := by
  have p := a.pos i
  have q := b.pos (i+1)
  have r := b.pos (i-1)
  unfold defect OPAC.Variation.Perm.combine
  by_cases z : i=0
  · subst i
    simp only [Int.zero_add,Int.zero_sub,b.sym,ite_true] at *
    rcases e with rfl|rfl <;> (try rw [b.sym 1]) <;> omega
  rw [ite_eq_right z];rcases e with rfl|rfl <;> omega

theorem fits (a : Census C N s) (b : Census T M t) (u : Int)
    (v : u≤C 0+T 0) : Test (OPAC.Variation.Perm.combine C T) u := by
  constructor
  · intro i
    have l := adjacentBound a b u (i-1) v i (by omega)
    have r := adjacentBound a b u (i+1) v i (by omega)
    have q := b.pos (i+1)
    have z := b.pos (i-1)
    have k := a.pos i
    have g := b.pos i
    have d : -OPAC.Variation.Perm.combine C T i≤defect (OPAC.Variation.Perm.combine C T) u i := by
      unfold defect;split
      · subst i;omega
      · omega
    have w : 0≤defect (OPAC.Variation.Perm.combine C T) u i := by unfold defect;omega
    rw [rest,OPAC.Variation.Perm.combine]
    rw [OPAC.Variation.Perm.combine] at d
    omega
  · have l := adjacentBound a b u (-1) v 0 (by omega)
    have r := adjacentBound a b u 1 v 0 (by omega)
    have d : u≤OPAC.Variation.Perm.combine C T 0+2*defect (OPAC.Variation.Perm.combine C T) u 0 := by unfold defect;omega
    have w : 0≤defect (OPAC.Variation.Perm.combine C T) u 0 := by unfold defect;omega
    rw [rest,OPAC.Variation.Perm.combine]
    rw [OPAC.Variation.Perm.combine] at d
    simp only [Int.zero_add,Int.zero_sub] at *
    rw [b.sym 1] at l d ⊢
    omega

theorem support {n h : Nat} {P B : Int → Int} (f : finite B) (e : P=expand h 1 B)
    (v : limit P n) (sy : ∀ i, B (-i)=B i) : limit B n := by
  obtain ⟨R,g⟩ := f
  have aux (k : Nat) (i : Int) (u : i< -(n:Int)) (l : i<(k:Int)-R) : B i=0 := by
    induction k generalizing i with
    | zero => exact g i (by omega)
    | succ k ih =>
      have d := difference h 1 B (i-h)
      rw [←e,Int.mul_one,Int.sub_add_cancel,v (i-h) (by omega),v (i-h-1) (by omega),
        ih (i-Fibre.width h 1) (by unfold Fibre.width;omega) (by unfold Fibre.width;omega)] at d
      omega
  intro i u
  rcases u with q|q
  · exact aux R i q (by omega)
  · rw [←sy];exact aux R (-i) (by omega) (by omega)

theorem available {n h : Nat} {r : Bool} {e : Int} (v : 2≤n) (c : Coefficients (world r v) h e) :
    ∃ B, limit B n ∧ mass (PartitionDP.preload r n).1=expand h 1 B ∧
      Test B (get (PartitionDP.preload r n).1 0) := by
  obtain ⟨C,T,N,M,s,t,a,b,q,w,_⟩ := c
  have f : finite (OPAC.Variation.Perm.combine C T) := by
    refine ⟨N+M+1,?_⟩
    intro i u
    rw [OPAC.Variation.Perm.combine,a.lim i (by omega),b.lim (i+1) (by omega),b.lim i (by omega),b.lim (i-1) (by omega)]
    rfl
  rw [←census r v,←fixedMass r v]
  have z : limit (world r v).n n := by
    rw [census r v];apply finiteMass;rw [(PartitionDP.histogram r n).1];simp [PartitionDP.keys]
  exact ⟨_,support f q z (centerSymm _ h 1 (by decide) f q),q,
    fits a b _ (by have := a.cap;have := b.cap;omega)⟩
#print axioms available
end OPAC.Engine
