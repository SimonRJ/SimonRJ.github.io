import CrankJZDiff
namespace OPAC.Crank.JZ

def dPP (r s : Nat) (n : Int) := PP r s n - PP r s (n-1)
theorem pairLow (r s : Nat) (n : Int) (h : n<0) : dPP r s n=0 := by
  rw [dPP,PPlow r s n h,PPlow r s _ (by omega),Int.sub_zero]
theorem pairStep (r s : Nat) (h : 1≤r) (n : Int) :
    dPP (r+1) s n=dPP r s n+dPP (r+1) s (n-↑(r+1:Nat)) := by
  unfold dPP
  rw [PPstep _ _ h n,PPstep _ _ h (n-1),show n-1-↑(r+1:Nat)=n-↑(r+1:Nat)-1 by omega]
  omega
theorem pairRight (r s : Nat) (h : 1≤s) (n : Int) :
    dPP r (s+1) n=dPP r s n+dPP r (s+1) (n-↑(s+1:Nat)) := by
  unfold dPP
  rw [PPright _ _ h n,PPright _ _ h (n-1),show n-1-↑(s+1:Nat)=n-↑(s+1:Nat)-1 by omega]
  omega

theorem dAtTwo (r : Nat) (hr : 2≤r) : d r 2=1 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases q : r=1
    · subst r;decide
    rw [dStep r (by omega),ih (by omega),dNegative _ _ (by omega),Int.add_zero]

theorem pairLower (s : Nat) (hs : 2≤s) (e : ∀ n : Int, 2≤n → 0≤d s n)
    (r : Nat) (hr : 1≤r) (n : Int) : d r n + P r (n-2) ≤ dPP r s n := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    by_cases b : n<0
    · rw [dNegative _ _ b,Plow _ _ (by omega),pairLow _ _ _ b];decide
    by_cases a : r=0
    · subst r
      change d 1 n+P 1 (n-2) ≤ d s n
      by_cases u : n=0
      · subst n;rw [dZero s];decide
      by_cases v : n=1
      · subst n;rw [dOne s];decide
      by_cases z : n=2
      · subst n;rw [dAtTwo _ hs];decide
      have y := e n (by omega)
      have p : d 1 n+P 1 (n-2)=0 := by
        simp [d,P,block,unit,show n≠0 by omega,show n-1≠0 by omega,show n-2≠0 by omega]
      rwa [p]
    refine descend (r+1) (by omega) (fun i => d (r+1) i+P (r+1) (i-2) ≤ dPP (r+1) s i)
      ?_ n (by omega)
    intro i v it
    have w := ih (by omega) i
    have j : d (r+1) (i-↑(r+1:Nat))+P (r+1) (i-↑(r+1:Nat)-2) ≤ dPP (r+1) s (i-↑(r+1:Nat)) := by
      by_cases e : ↑(r+1:Nat)≤i
      · exact it e
      rw [dNegative _ _ (by omega),Plow _ _ (by omega),pairLow _ _ _ (by omega)];decide
    rw [dStep r (by omega),Pstep _ (by omega),pairStep _ _ (by omega),
      show i-2-↑(r+1:Nat)=i-↑(r+1:Nat)-2 by omega]
    omega

theorem pThreeLower (n : Int) (h : 2≤n) : 1≤P 3 n := by
  refine descend 3 (by decide) (fun i => 2≤i → 1≤P 3 i) ?_ n (by omega) h
  intro i a ih u
  by_cases e : i<5
  · have : i=2 ∨ i=3 ∨ i=4 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  rw [Pstep 2 (by decide)]
  exact Int.le_trans (ih (by omega) (by omega)) (Int.le_add_of_nonneg_left (Ppos _ _))

theorem pair35 (n : Int) (h : 2≤n) : 0≤dPP 3 5 n := by
  have t := pairLower 5 (by decide) dFive 3 (by decide) n
  have a := dThreeBound n
  by_cases q : 4≤n
  · have := pThreeLower (n-2) (by omega);omega
  have : n=2 ∨ n=3 := by omega
  rcases this with rfl|rfl <;> decide

theorem pair45 (n : Int) (h : 2≤n) : 0≤dPP 4 5 n := by
  refine descend 4 (by decide) (fun i => 2≤i → 0≤dPP 4 5 i) ?_ n (by omega) h
  intro i a ih u
  by_cases q : 6≤i
  · rw [pairStep 3 5 (by decide)]
    exact Int.add_nonneg (pair35 i u) (ih (by omega) (by omega))
  have : i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

theorem pair46 (n : Int) (h : 2≤n) : 0≤dPP 4 6 n := by
  refine descend 6 (by decide) (fun i => 2≤i → 0≤dPP 4 6 i) ?_ n (by omega) h
  intro i a ih u
  by_cases q : 8≤i
  · rw [pairRight 4 5 (by decide)]
    exact Int.add_nonneg (pair45 i u) (ih (by omega) (by omega))
  have : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem dPPGap (r : Nat) (hr : 3≤r) (n : Int) (h : 2≤n) : 0≤dPP r (r+2) n := by
  by_cases a : r=3
  · subst r;exact pair35 _ h
  by_cases b : r=4
  · subst r;exact pair46 _ h
  apply Int.le_trans _ (pairLower _ (by omega) (dMany _ (by omega)) r (by omega) n)
  by_cases q : r=6
  · subst r
    by_cases e : n=7 ∨ n=13
    · rcases e with rfl|rfl <;> decide +kernel
    exact Int.add_nonneg (dSix _ h (by omega) (by omega)) (Ppos _ _)
  by_cases z : r=5
  · subst r;exact Int.add_nonneg (dFive _ h) (Ppos _ _)
  exact Int.add_nonneg (dMany _ (by omega) _ h) (Ppos _ _)

#print axioms dPPGap
end OPAC.Crank.JZ
