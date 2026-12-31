import Construct
namespace OPAC.Variation.Perm
open OPAC.Steps OPAC.Jumps OPAC.Fibre
noncomputable section
open Classical
variable {p h : Int} {X : Type} {A : World X} {F : Bij X X} {n : Nat}
theorem defectLe {p : Int} (hp : 3≤p) (o : Cycle p) : exceptional o≤excess o := by
  unfold exceptional
  split
  · exact (estimates hp o).1
  · rename_i g
    apply wide_excess hp o (a:=0)
    simp only [Int.mul_zero,Int.add_zero]
    apply Classical.byContradiction
    intro v
    apply g
    intro x m y t
    have z : ¬p+1≤y-x := fun q => v ⟨x,m,y,t,q⟩
    have d : y-x≠p := by
      intro b
      have a : y%p=x%p := by rw [show y=x+p by omega,Int.add_emod_right]
      have := sameResidue hp t m a
      omega
    omega

def Exceptions (l : Laws A n F) := count (extracted l) exceptional

theorem exactOrder (l : Laws A n F) (x : X) (k : Nat) :
    Fibre.run F.f x k=x ↔ k%period n=0 := by
  constructor
  · intro w
    have u := stepRun l x k
    rw [w] at u
    have t := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp u.symm
    rw [show A.wt x+(k:Int)-A.wt x=k by omega] at t
    exact_mod_cast t
  · intro w
    obtain ⟨j,e⟩ := Nat.dvd_of_mod_eq_zero w
    rw [e]
    clear e
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,runAdd,l.cycle,ih]

theorem costLower (l : Laws A n F) (hp : 3≤modulus n) :
    price A n (count (extracted l) excess) ≤ Cost A F := by
  have t := totalLower hp (extracted l)
  have z := orbitCount hp (weightList l)
  rw [Scores,List.length_map] at z
  rw [costWords l] at t
  unfold price;rw [z];exact t

theorem exLower {B : Int → Int} {N : Nat} (l : Laws A n F) (hp : 3≤modulus n)
    (fin : limit B N) (eq : A.n=expand n 1 B) (cap : Spread A F (modulus n+1)) :
    Dsum B A.s N ≤ Exceptions l :=
  globalLower l hp ⟨N,fin⟩ eq N exceptional
    (fun o m => capCharge hp n o (fromWords l cap m) _ (ndSpan N))

theorem costUniversal {B : Int → Int} {N : Nat} (l : Laws A n F) (hp : 3≤modulus n)
    (fin : limit B N) (eq : A.n=expand n 1 B) :
    price A n (Dsum B A.s N) ≤ Cost A F := by
  have t := globalLower l hp ⟨N,fin⟩ eq N excess (fun o _ => allEdges hp n o _ (ndSpan N))
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.add_le_add_left t _) (by omega))
    (costLower l hp)

theorem jumpUniversal {B : Int → Int} {N : Nat} (l : Laws A n F) (hp : 3≤modulus n)
    (fin : limit B N) (eq : A.n=expand n 1 B) (x : X) {b : Int} (j : Jumps A F b) :
    optimum (modulus n) (Dsum B A.s N)≤b := by
  have existsO : ∃ o, o∈extracted l := by
    have v := weightList l
    have m : A.wt x∈weights (extracted l) := v.mem_iff.mpr (List.mem_map.mpr ⟨x,A.full x,rfl⟩)
    obtain ⟨o,u,_⟩ := List.mem_flatMap.mp m
    exact ⟨o,u⟩
  obtain ⟨o,m⟩ := existsO
  have ne : cyclic o.xs≠[] := by
    have z := (countCycle o.xs).2
    have := o.len
    intro e;rw [e,List.length_nil] at z;omega
  have lb := jumpLower (by decide) (by omega) _ o.step (countCycle _).1 ne (fromJumps l j m)
  unfold optimum
  split
  · omega
  · rename_i u
    apply Classical.byContradiction; intro w
    have z : count (extracted l) excess=0 := by
      change Fibre.total _ _=_
      rw [byTerms (extracted l) (g:=fun _ => 0) (fun y v => (estimates hp y).2.2.2
        (fun d r => Int.le_trans (fromJumps l j v d r) (by omega))),totalConst,Int.mul_zero]
    have t := globalLower l hp ⟨N,fin⟩ eq N excess (fun y _ => allEdges hp n y _ (ndSpan N))
    have q := totalLE (span N) (f:=fun _ => 0) (g:=defect B A.s)
      (fun i => by unfold defect;omega)
    rw [totalConst,Int.mul_zero] at q
    unfold Dsum at u
    omega

def Optimal (A : World X) (n : Nat) (e : Int) :=
  ∃ (F : Bij X X) (l : Laws A n F),
    (∀ x k, Fibre.run F.f x k=x ↔ k%period n=0) ∧
    Spread A F (optimum (modulus n) e) ∧ Jumps A F (optimum (modulus n) e) ∧
    Cost A F=price A n e ∧ Exceptions l=e

def Bounds (A : World X) (n : Nat) (e : Int) :=
  ∀ (F : Bij X X) (l : Laws A n F),
    (∀ b, Spread A F b → optimum (modulus n) e ≤ b) ∧
    (∀ b, Jumps A F b → optimum (modulus n) e ≤ b) ∧
    price A n e ≤ Cost A F ∧ (Spread A F (modulus n+1) → e≤Exceptions l)

theorem universal {B : Int → Int} {N : Nat} (big : 1≤n) (x : X)
    (fin : limit B N) (eq : A.n=expand n 1 B) :
    Bounds A n (Dsum B A.s N) ∧
    ((∃ F, Laws A n F ∧ Spread A F (modulus n+1)) ↔ Test B A.s) ∧
    (Test B A.s → Optimal A n (Dsum B A.s N)) := by
  have hp : 3≤modulus n := by unfold modulus period;omega
  have ready (g : Test B A.s) : Optimal A n (Dsum B A.s N) := by
    obtain ⟨F,l,s,c⟩ := construct big fin eq g
    refine ⟨F,l,exactOrder l,s,spreadJumps l s,c,?_⟩
    have cap : Spread A F (modulus n+1) := by
      intro y i;have := s y i;unfold optimum at this;split at this <;> omega
    have lo := exLower l hp fin eq cap
    have u : Exceptions l ≤ count (extracted l) excess :=
      totalLE _ (f:=exceptional) (g:=excess) (defectLe hp)
    have t := costLower l hp
    rw [c] at t
    unfold price at t
    have := Int.le_of_mul_le_mul_left t (by omega)
    omega
  refine ⟨fun _ l => ⟨fun _ s => jumpUniversal l hp fin eq x (spreadJumps l s),
    fun _ j => jumpUniversal l hp fin eq x j,costUniversal l hp fin eq,exLower l hp fin eq⟩,
    ⟨fun ⟨_,l,s⟩ => necessary l hp ⟨N,fin⟩ eq s,?_⟩,ready⟩
  intro g
  obtain ⟨F,l,_,s,_⟩ := ready g
  refine ⟨F,l,fun y i => ?_⟩
  have := s y i;unfold optimum at this;split at this <;> omega

#print axioms universal
