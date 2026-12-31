import VariationRank

/-! Interior residue steps. All upper bounds are obtained by powers of
one permutation; all lower bounds hold for arbitrary admissible permutations. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Steps OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {F : Bij X X} {h a k n : Nat} {e : Int}

structure Advance (A : World X) (h a : Nat) (F : Bij X X) : Prop where
  step : ∀ x, (A.wt (F.f x)-A.wt x)%modulus h=(a:Int)%modulus h
  cycle : ∀ x, Fibre.run F.f x (period h)=x
  flip : ∀ x, F.f (A.rev x)=A.rev (F.g x)

theorem powRun (F : Bij X X) (x : X) (a k : Nat) :
    Fibre.run (power F a).f x k=Fibre.run F.f x (k*a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ranSucc,ih,Nat.succ_mul,runAdd];rfl

theorem powRes (g : Advance A h a F) (x : X) (k : Nat) :
    (A.wt (Fibre.run F.f x k)-A.wt x)%modulus h=((k:Int)*a)%modulus h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ranSucc,show A.wt (F.f (Fibre.run F.f x k))-A.wt x=
      (A.wt (F.f (Fibre.run F.f x k))-A.wt (Fibre.run F.f x k))+
      (A.wt (Fibre.run F.f x k)-A.wt x) by omega]
    rw [Int.add_emod,g.step,ih,←Int.add_emod]
    congr 1
    simp only [Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem powLaw (g : Advance A h a F) (k : Nat) : Advance A h (k*a) (power F k) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [Int.natCast_mul]
    exact powRes g x k
  · intro x
    rw [powRun]
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,runAdd,ih,g.cycle]
  · intro x
    change Fibre.run F.f (A.rev x) k=A.rev (Fibre.run F.g x k)
    induction k with
    | zero => rfl
    | succ k ih => rw [ranSucc,ih,g.flip,ranSucc]

theorem powOne (l : Laws A h F) (a : Nat) : Advance A h a (power F a) := by
  have g : Advance A h 1 F := ⟨l.step,l.cycle,l.flip⟩
  simpa using powLaw g a

theorem inverseStep (hs : h=2 ∨ h=3 ∨ h=5) (lo : 2≤a) (hi : a≤period h-2) :
    ∃ k : Nat, ((k:Int)*a)%modulus h=1%modulus h := by
  have t : (∃ k : Fin 11, ((k.val:Int)*a)%modulus h=1%modulus h) := by
    have d : ∀ j : Fin 6, ∀ i : Fin 11,
        (j.val=2 ∨ j.val=3 ∨ j.val=5) → 2≤i.val → i.val≤period j.val-2 →
        ∃ k : Fin 11, ((k.val:Int)*i.val)%modulus j.val=1%modulus j.val := by decide +kernel
    exact d ⟨h,by omega⟩ ⟨a,by unfold period at hi;omega⟩ hs lo hi
  obtain ⟨k,v⟩ := t
  exact ⟨k.val,v⟩

theorem spreadInverse (hs : h=2 ∨ h=3 ∨ h=5) (lo : 2≤a) (hi : a≤period h-2)
    (g : Advance A h a F) (b : Int) (u : Spread A F b)
    (w : ∀ {G}, Laws A h G → Spread A G b → modulus h+1≤b) : modulus h+1≤b := by
  obtain ⟨k,r⟩ := inverseStep hs lo hi
  have t := powLaw g k
  have l : Laws A h (power F k) := ⟨fun x => (powRes g x k).trans r,t.cycle,t.flip⟩
  apply w l
  intro x i
  rw [powRun]
  exact u x _

def allJumps (A : World X) (F : Bij X X) :=
  A.all.map (fun x => A.wt (F.f x)-A.wt x)

theorem jumpData (g : Advance A h a F) :
    (allJumps A F).sum=0 ∧ Moves (modulus h) a (allJumps A F) ∧
    variation (allJumps A F)=Cost A F ∧ (allJumps A F).length=A.all.length ∧
    (∀ b, BoundedBy b (allJumps A F) ↔ Jumps A F b) := by
  refine ⟨?_,?_,?_,by simp [allJumps],?_⟩
  · change Fibre.total A.all (fun x => A.wt (F.f x)-A.wt x)=0
    rw [totalSub,←changeVar A.toEnum A.toEnum F A.wt,Int.sub_self]
  · intro d m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact g.step _
  · simp [Cost,allJumps,Fibre.total,variation,Function.comp_def]
  · intro b
    constructor
    · intro t x
      exact t _ (List.mem_map.mpr ⟨x,A.full x,rfl⟩)
    · intro t d m
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact t _

theorem costCriterion (lo : 2≤a) (hi : a≤period h-2)
    (g : Advance A h a F) (d : (A.all.length:Int)=modulus h*((A.all.length:Int)/modulus h)) :
    let goal := 2*(a:Int)*(modulus h-a)*((A.all.length:Int)/modulus h)
    goal ≤ Cost A F ∧ (goal=Cost A F ↔ Minimal (modulus h) a (allJumps A F)) := by
  obtain ⟨z,r,v,q,_⟩ := jumpData g
  have t := zeroSum (p:=modulus h) (a:=a) (by omega)
    (by unfold modulus;omega) _ r z
  dsimp only at t ⊢
  rw [q,v,d] at t
  rw [show 2*(a:Int)*(modulus h-a)*(modulus h*((A.all.length:Int)/modulus h))=
      modulus h*(2*(a:Int)*(modulus h-a)*((A.all.length:Int)/modulus h)) by grind] at t
  exact ⟨Int.le_of_mul_le_mul_left t.1 (room _),
    ⟨fun e => t.2.mp (by rw [e]),fun u => Int.eq_of_mul_eq_mul_left
      (Int.ne_of_gt (room _)) (t.2.mpr u)⟩⟩

theorem divided (l : Laws A h F) :
    (A.all.length:Int)=modulus h*((A.all.length:Int)/modulus h) := by
  have t := weightList l
  have e := cardinality (extracted l)
  rw [t.length_eq,Scores,List.length_map] at e
  rw [e,Int.mul_comm,Int.mul_ediv_cancel _ (Int.ne_of_gt (room h)),Int.mul_comm]

def OtherLower (A : World X) (h a : Nat) :=
  ∀ {G}, Advance A h a G →
  (∀ b, Spread A G b → modulus h+1≤b) ∧
  (∀ b, Jumps A G b → max (a:Int) (modulus h-a)≤b) ∧
  2*(a:Int)*(modulus h-a)*((A.all.length:Int)/modulus h) ≤ Cost A G

def OtherSharp (A : World X) (h a : Nat) (G : Bij X X) :=
  Advance A h a G ∧ Spread A G (modulus h+1) ∧
  Jumps A G (max (a:Int) (modulus h-a)) ∧
  Cost A G=2*(a:Int)*(modulus h-a)*((A.all.length:Int)/modulus h)

theorem otherLower (hs : h=2 ∨ h=3 ∨ h=5) (lo : 2≤a) (hi : a≤period h-2)
    (l : Laws A h F) (w : ∀ {G}, (q : Laws A h G) → Lower q e) : OtherLower A h a := by
  intro G g
  obtain ⟨z,r,_,q,t⟩ := jumpData g
  have ne : allJumps A G≠[] := by
    intro d
    have b : A.all=[] := by rw [d,List.length_nil] at q;exact List.length_eq_zero_iff.mp q.symm
    have u : Spread A F 0 := by intro x;have := A.full x;rw [b] at this;simp at this
    have := (w l).1 _ u
    have := room h
    omega
  exact ⟨fun b s => spreadInverse hs lo hi g b s (fun q => (w q).1 _),
    fun b u => jumpLower (p:=modulus h) (a:=a) (by omega) (by unfold modulus;omega)
      _ r z ne ((t b).mpr u), (costCriterion lo hi g (divided l)).1⟩

theorem otherSharp (hs : h=2 ∨ h=3 ∨ h=5) (lo : 2≤a) (hi : a≤period h-2)
    (l : Laws A h F) (s : Spread A F (modulus h+1)) :
    OtherSharp A h a (power F a) := by
  have hp : 5≤modulus h := by unfold modulus period;omega
  have u : (a:Int)≤modulus h-2 := by unfold modulus;omega
  have g := powOne l a
  have z : Jumps A (power F a) (modulus h+1) := by
    intro x
    have r := s x a
    have t := s (Fibre.run F.f x a) (period h-a)
    rw [←runAdd,show a+(period h-a)=period h by omega,l.cycle] at t
    change ((A.wt (Fibre.run F.f x a)-A.wt x).natAbs:Int)≤_
    omega
  have m (x : X) : Steps.Short (modulus h) a (A.wt ((power F a).f x)-A.wt x) :=
    Steps.spread hp (by omega) u (g.step x) (z x)
  refine ⟨g,?_,?_,?_⟩
  · intro x i;rw [powRun];exact s x _
  · intro x;rcases m x with b|b <;> omega
  · symm
    apply (costCriterion lo hi g (divided l)).2.mpr
    intro d q
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp q
    exact m x

#print axioms inverseStep
#print axioms costCriterion
#print axioms otherLower
#print axioms otherSharp
end
end OPAC.Variation.Perm
