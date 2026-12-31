import VariationPeriod

/-! Spread, maximum jump and interior-step total variation without
any requirement on reflection or even on orbit lengths. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Steps OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {F : Bij X X} {h a n k : Nat} {K : Int}

def Residues (A : World X) (h a : Nat) (F : Bij X X) :=
  ∀ x, (A.wt (F.f x)-A.wt x)%modulus h=(a:Int)%modulus h

theorem residuesRun (u : Residues A h a F) (x : X) (i : Nat) :
    (A.wt (Fibre.run F.f x i)-A.wt x)%modulus h=((i:Int)*a)%modulus h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ranSucc,show A.wt (F.f (Fibre.run F.f x i))-A.wt x=
      (A.wt (F.f (Fibre.run F.f x i))-A.wt (Fibre.run F.f x i))+
      (A.wt (Fibre.run F.f x i)-A.wt x) by omega]
    rw [Int.add_emod,u,ih,←Int.add_emod]
    congr 1
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem inverseAll (hs : h=2 ∨ h=3 ∨ h=5) (lo : 1≤a) (hi : a<period h) :
    ∃ i : Nat, ((i:Int)*a)%modulus h=1%modulus h := by
  by_cases b : a=1
  · subst a;exact ⟨1,rfl⟩
  by_cases t : a=period h-1
  · subst a
    exact ⟨period h-1,by rcases hs with rfl|rfl|rfl <;> decide⟩
  exact inverseStep hs (by omega) (by omega)

theorem leastGap (s : Profile K (Scores A)) (hs : h=2 ∨ h=3 ∨ h=5) :
    ∃ x, ∀ y, (A.wt y-A.wt x)%modulus h=1%modulus h →
      modulus h+1≤A.wt y-A.wt x := by
  have q : -K∈Scores A := List.count_pos_iff.mp (by rw [s.low];decide)
  obtain ⟨x,_,e⟩ := List.mem_map.mp q
  refine ⟨x,?_⟩
  intro y u
  have w := s.ends (A.wt y) (List.mem_map.mpr ⟨y,A.full y,rfl⟩)
  rcases hs with rfl|rfl|rfl <;> unfold modulus period at * <;> omega

theorem freeSpread (s : Profile K (Scores A)) (hs : h=2 ∨ h=3 ∨ h=5)
    (lo : 1≤a) (hi : a<period h) (u : Residues A h a F)
    (b : Int) (w : Spread A F b) : modulus h+1≤b := by
  obtain ⟨x,g⟩ := leastGap s hs
  obtain ⟨i,t⟩ := inverseAll hs lo hi
  exact Int.le_trans (g _ ((residuesRun u x i).trans t)) (w x i)

theorem freeJump (s : Profile K (Scores A)) (hs : h=2 ∨ h=3 ∨ h=5)
    (u : Residues A h a F) (d : a=1 ∨ a=period h-1)
    (b : Int) (w : Jumps A F b) : modulus h+1≤b := by
  obtain ⟨x,g⟩ := leastGap s hs
  rcases d with rfl|rfl
  · have := g _ (u x)
    have := w x
    omega
  · have t := u (F.g x)
    have z := w (F.g x)
    rw [F.right] at t z
    have e : (A.wt (F.g x)-A.wt x)%modulus h=1%modulus h := by
      rcases hs with rfl|rfl|rfl <;> unfold modulus period at * <;> omega
    have := g _ e
    omega

theorem freeInterior (s : Profile K (Scores A)) (hs : h=2 ∨ h=3 ∨ h=5)
    (lo : 2≤a) (hi : a≤period h-2) (u : Residues A h a F) :
    (∀ b, Jumps A F b → max (a:Int) (modulus h-a)≤b) ∧
    2*(a:Int)*(modulus h-a)*((A.all.length:Int)/modulus h) ≤ Cost A F := by
  have z : (allJumps A F).sum=0 := by
    change Fibre.total A.all (fun x => A.wt (F.f x)-A.wt x)=0
    rw [totalSub,←changeVar A.toEnum A.toEnum F A.wt,Int.sub_self]
  have r : Moves (modulus h) a (allJumps A F) := by
    intro d m;obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact u _
  have v : variation (allJumps A F)=Cost A F := by
    simp [Cost,allJumps,Fibre.total,variation,Function.comp_def]
  have q : (allJumps A F).length=A.all.length := by simp [allJumps]
  have ne : allJumps A F≠[] := by
    obtain ⟨x,_⟩ := leastGap s hs
    intro e
    have m : A.wt (F.f x)-A.wt x∈allJumps A F := List.mem_map.mpr ⟨x,A.full x,rfl⟩
    rw [e] at m;simp at m
  have p : (a:Int)<modulus h := by unfold modulus;omega
  constructor
  · intro b w
    apply jumpLower (by omega) p _ r z ne
    intro d m;obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact w x
  · have t := (zeroSum (by omega) p _ r z).1
    rw [q,v] at t
    have d := Int.emod_add_mul_ediv (A.all.length:Int) (modulus h)
    have e := Int.emod_nonneg (A.all.length:Int) (Int.ne_of_gt (room h))
    have f := Int.mul_le_mul_of_nonneg_left
      (show modulus h*((A.all.length:Int)/modulus h)≤(A.all.length:Int) by omega)
      (show 0≤2*(a:Int)*(modulus h-a) by
        exact Int.mul_nonneg (by omega) (by omega))
    rw [show 2*(a:Int)*(modulus h-a)*(modulus h*((A.all.length:Int)/modulus h))=
      modulus h*(2*(a:Int)*(modulus h-a)*((A.all.length:Int)/modulus h)) by grind] at f
    exact Int.le_of_mul_le_mul_left (Int.le_trans f t) (room h)

def FreeBounds (A : World X) (h : Nat) :=
  ∀ a, 1≤a → a<period h → ∀ {F}, Residues A h a F →
  (∀ b, Spread A F b → modulus h+1≤b) ∧
  ((a=1 ∨ a=period h-1) → ∀ b, Jumps A F b → modulus h+1≤b) ∧
  (2≤a → a≤period h-2 →
    (∀ b, Jumps A F b → max (a:Int) (modulus h-a)≤b) ∧
    2*(a:Int)*(modulus h-a)*((A.all.length:Int)/modulus h) ≤ Cost A F)

theorem freeBounds (s : Profile K (Scores A)) (hs : h=2 ∨ h=3 ∨ h=5) : FreeBounds A h :=
  fun _ lo hi _ u => ⟨freeSpread s hs lo hi u,freeJump s hs u,fun l r => freeInterior s hs l r u⟩

theorem rankFree (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    FreeBounds (Crank.rankWorld n) h := by
  apply freeBounds (K:=(n:Int)-1) _ (by omega)
  rw [rankScores]
  exact (inventories (by omega)).1

theorem crankFree (v : 2≤n)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) :
    FreeBounds (Crank.ordinary v) h := by
  apply freeBounds (K:=n) _ (by omega)
  rw [crankScores]
  exact (inventories (by omega)).2

#print axioms rankFree
#print axioms crankFree
end
end OPAC.Variation.Perm
