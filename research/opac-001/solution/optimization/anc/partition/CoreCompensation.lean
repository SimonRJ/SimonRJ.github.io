import CorePairing
namespace OPAC.Core.Charges
open List

/-- The two exceptional parity classes are 11111 and 10011. -/
def Bad (x : Five) := x.e=1 ∧ x.a%2=1 ∧ x.d%2=1 ∧ x.b%2=x.c%2
instance (x : Five) : Decidable (Bad x) := by unfold Bad;infer_instance

def W0 (x : Five) : Five := ⟨x.a,x.b-2,x.c,x.d+1,x.e+1⟩
def W1 (x : Five) : Five := ⟨x.a+1,x.b,x.c-2,x.d,x.e+1⟩
def V (x : Five) : Five := ⟨x.a-1,x.b+1,x.c+1,x.d-1,x.e⟩
def targets (x : Five) :=
  if x.b%2=1 then
    if 1≤x.b then [W0 x] else if 1≤x.c then [W1 x] else [V x]
  else if x.b+x.c<0 then [V x] else [W0 x,W1 x]

theorem target_mem {x y : Five} (h : y∈targets x) :
    y=W0 x ∨ y=W1 x ∨ y=V x := by
  unfold targets at h
  split at h <;> split at h <;> try split at h
  all_goals simp at h;grind

theorem displacement (x : Five) (h : x.sum=1) (b : Bad x) :
    (W0 x).Q=x.Q+6-5*x.b ∧ (W1 x).Q=x.Q+6-5*x.c ∧
    (V x).Q=x.Q+7+5*(x.b+x.c) := by
  have e := b.1
  have f : x.a= -x.b-x.c-x.d := by unfold Five.sum at h;omega
  simp only [W0,W1,V,Five.Q,e,f]
  grind

theorem feasible {x y : Five} (h : x.sum=1) (b : Bad x) (m : y∈targets x) :
    y.sum=1 ∧ 0<y.e ∧ ¬Bad y ∧ delta x.Z y=1 := by
  have s : y.sum=1 ∧ 0<y.e ∧ ¬Bad y ∧ y.Z≤x.Z ∧ x.Z<y.Z+5*y.e ∧ (x.Z-y.Z)%5=0 := by
    rcases target_mem m with rfl|rfl|rfl <;>
      simp only [W0,W1,V,Five.sum,Five.Z,Five.rho,Five.L,Bad] at * <;> omega
  exact ⟨s.1,s.2.1,s.2.2.1,by rw [slot _ _ s.1 (by omega),ite_eq_left s.2.2.2]⟩

theorem disjoint {x y z : Five} (a : Bad x) (b : Bad y) (w : x.Z=y.Z)
    (u : z∈targets x) (v : z∈targets y) : x=y := by
  rcases target_mem u with rfl|rfl|rfl <;> rcases target_mem v with e|e|e <;>
    cases x <;> cases y <;>
    simp only [W0,W1,V,Five.mk.injEq,Bad,Five.Z,Five.rho,Five.L] at * <;> omega

theorem targets_nd (x : Five) : (targets x).Nodup := by
  have e : W0 x≠W1 x := by simp [W0,W1];omega
  unfold targets
  split <;> split <;> try split
  all_goals simp [e]

def group (x : Five) := x::targets x

theorem active {n : Nat} (h : n%5=4) {j i : Int} {x : Five} (u : x∈support n)
    (v : value n j i x<0) : 0<x.e ∧ delta i x=1 ∧ kernel n j x<0 := by
  have a := support_good h u
  rw [value,slot _ _ a.1 a.2] at v
  rw [slot _ _ a.1 a.2]
  split at v
  · rename_i e;rw [ite_eq_left e];omega
  · omega

def Regular := ∀ (n : Nat), n%5=4 → ∀ j x, x.sum=1 → 0<x.e → ¬Bad x → 0≤kernel n j x

theorem source {n : Nat} (h : n%5=4) (r : Regular)
    {j i : Int} {x : Five} (u : x∈support n) (v : value n j i x<0) :
    Bad x ∧ x.Z=i := by
  obtain ⟨p,d,e⟩ := active h u v
  have a := (support_good h u).1
  have b : Bad x := by
    apply Classical.byContradiction
    intro y
    exact (Int.not_le_of_gt e) (r n h j x a p y)
  have k := b.1
  rw [slot _ _ a (by omega)] at d
  split at d <;> exact ⟨b,by omega⟩

theorem group_nd {l : List Five} (n : l.Nodup) {i : Int}
    (u : ∀ x∈l, x.sum=1 ∧ Bad x ∧ x.Z=i) :
    (l.flatMap group).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x m
    obtain ⟨a,b,_⟩ := u _ m
    exact List.nodup_cons.mpr ⟨fun t => (feasible a b t).2.2.1 b,targets_nd x⟩
  · apply List.Pairwise.imp_of_mem _ n
    intro x y p q ne z f w g e
    subst w
    obtain ⟨a,b,c⟩ := u _ p
    obtain ⟨d,k,m⟩ := u _ q
    rcases List.mem_cons.mp f with rfl|f <;> rcases List.mem_cons.mp g with rfl|g
    · exact ne rfl
    · exact (feasible d k g).2.2.1 b
    · exact (feasible a b f).2.2.1 k
    · exact ne (disjoint b k (c.trans m.symm) f g)

#print axioms group_nd
#print axioms displacement
end OPAC.Core.Charges
