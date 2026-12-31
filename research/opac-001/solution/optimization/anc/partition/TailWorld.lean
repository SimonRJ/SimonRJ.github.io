import TailCentre

/-! Realising the coefficient calculation on the partition world.
Finiteness at the negative end uses the explicit modified residue
cycles, independently of positivity and of the rank inequalities. -/
namespace OPAC.Tail
open OPAC.Port

def partEnum (N : Nat) : Fibre.Enum (Part N) where
  all := (parts N).attachWith _ (fun x hx => (partsEq N x).mp hx)
  nodup := Fibre.ndAttach (ndParts N) _
  full x := (List.mem_attachWith _ x).mpr ((partsEq N x.val).mpr x.property)

theorem enumCount (N : Nat) (f : Shape → Bool) :
    (((parts N).filter f).length : Int) =
      Fibre.num (partEnum N) (fun x => f x.val=true) := by
  unfold Fibre.num Fibre.total partEnum
  dsimp only
  rw [List.attachWith_map_val (f:=fun y => Fibre.ind (f y=true))]
  induction parts N with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    cases e : f x <;> simp [ih,Int.add_comm]

theorem rowNotColumn (N : Nat) (hi : 4≤N) {x : Part N} (row : x.val=[N]) :
    conjugate x.val ≠ [N] := by
  intro col
  have e := (conjugation _ x.property.1).2.1
  rw [col,row,show rank [N]=(N:Int)-1 by rfl] at e
  omega

theorem flip (N : Nat) (hi : 4≤N) (x : Part N) :
    Modified.M N (transpose x).val = -Modified.M N x.val := by
  change Modified.M N (conjugate x.val) = _
  have e := conjugation _ x.property.1
  rw [Modified.M,Modified.M,e.2.2.2,e.2.1]
  by_cases r : x.val=[N]
  · rw [ite_eq_right (rowNotColumn N hi r),ite_eq_left r,ite_eq_left r]
    omega
  rw [ite_eq_right r,ite_eq_right r]
  split <;> omega

def rankWorld (N : Nat) (hi : 4≤N) : Fibre.World (Part N) where
  toEnum := partEnum N
  wt x := Modified.M N x.val
  rev := transpose
  inv := Modified.twiceJ
  flip := flip N hi

theorem hist (N : Nat) (hi : 4≤N) : (rankWorld N hi).n=A N := by
  funext m
  rw [A,enumCount]
  simp only [decide_eq_true_eq];rfl

theorem fixed (N : Nat) (hi : 4≤N) : (rankWorld N hi).s=s N := by
  rw [s,self,enumCount]
  simp only [decide_eq_true_eq]
  unfold Fibre.World.s Fibre.num
  apply Fibre.byTerms
  intro x _
  have e : (rankWorld N hi).rev x=x ↔ conjugate x.val=x.val :=
    ⟨fun t => congrArg Subtype.val t,fun t => Subtype.ext t⟩
  exact congrArg Fibre.ind (propext e)

theorem residueStep (N p : Nat) (ok : admissible N p) :
    ∃ f : Part N → Part N, Modified.Laws p N f := by
  rcases ok with ⟨rfl,r⟩|⟨rfl,r⟩
  · exact ⟨_,Modified.cycles false N (by simp [good];omega)⟩
  · exact ⟨_,Modified.cycles true N (by simp [good];omega)⟩

def stepBij {N p : Nat} (f : Part N → Part N) (g : Modified.Laws p N f) :
    Fibre.Bij (Part N) (Part N) where
  f := f
  g x := Modified.run f x (p-1)
  left x := (g x).2.2.2.2.1
  right x := (g x).2.2.2.1

theorem stepResidue {N p : Nat} (hp : p=5 ∨ p=7) {f : Part N → Part N}
    (g : Modified.Laws p N f) (x : Part N) (i : Int) :
    Modified.M N (f x).val % p = (i+1)%p ↔ Modified.M N x.val % p = i%p := by
  have t := (g x).1 1
  change Modified.modRank p (f x)=(Modified.modRank p x+1)%p at t
  unfold Modified.modRank at t
  rcases hp with rfl|rfl <;> omega

theorem lengthSum {x : Shape} {b : Nat} (v : Valid b x) : x.length ≤ x.sum := by
  induction x generalizing b with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨h,_,u⟩ := v
    have := ih u
    rw [List.sum_cons,List.length_cons];omega

theorem boundedBelow {N : Nat} (hi : 4≤N) (x : Part N) :
    -(N:Int)≤Modified.M N x.val := by
  have h := lengthSum x.property.1
  have e := x.property.2
  unfold Modified.M
  split <;> try omega
  split <;> try omega
  simp [rank];omega

theorem zeroLeft (N p : Nat) (ok : admissible N p) (hi : 4≤N) (x : Int)
    (b : x+p≤-(N:Int)) : C N p x=0 := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  obtain ⟨f,g⟩ := residueStep N p ok
  rw [C,upper,upper,enumCount,enumCount,Int.sub_eq_zero]
  simp only [decide_eq_true_eq]
  unfold Fibre.num
  symm
  rw [Fibre.changeVar (partEnum N) (partEnum N) (stepBij f g)]
  apply Fibre.byTerms
  intro y _
  have z := stepResidue hp g y (x+p-1)
  rw [show x+(p:Int)-1+1=x+p by omega] at z
  have r : (x+p≤Modified.M N (f y).val ∧ Modified.M N (f y).val % p=(x+p)%p) ↔
      (x+p-1≤Modified.M N y.val ∧ Modified.M N y.val % p=(x+p-1)%p) := by
    have v := boundedBelow hi (f y)
    have w := boundedBelow hi y
    rw [z]
    omega
  exact congrArg Fibre.ind (propext r)

theorem centredFinite (N p : Nat) (ok : admissible N p) (hi : 4≤N) :
    Fibre.finite (centred N p) := by
  have hp : p=5 ∨ p=7 := by unfold admissible at ok;omega
  refine ⟨N+p,?_⟩
  intro i g
  unfold centred
  rcases g with l|r
  · exact zeroLeft N p ok hi _ (by omega)
  · exact zeroRight N p hp hi _ (by omega)

theorem worldExpansion (N p : Nat) (hi : 4≤N) (hp : p=5 ∨ p=7) :
    (rankWorld N hi).n = Fibre.expand (p/2) 1 (centred N p) := by
  rw [hist,convertCentred N p hp]

theorem symmetry (N p : Nat) (ok : admissible N p) (hi : 4≤N) :
    ∀ i, centred N p (-i)=centred N p i :=
  Fibre.centerSymm (rankWorld N hi) (p/2) 1 (by decide) (centredFinite N p ok hi)
    (worldExpansion _ _ _ (by unfold admissible at ok;omega))

#print axioms hist
#print axioms fixed
#print axioms centredFinite
#print axioms symmetry
end OPAC.Tail
