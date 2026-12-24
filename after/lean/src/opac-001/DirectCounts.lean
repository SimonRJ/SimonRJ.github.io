import DirectReflections
/-!
Explicit representatives of the dihedral orbits and their counts.
An arbitrary order on shapes is used solely to choose one representative
of each two-element pair of seeds.
-/
namespace OPAC.Port.Direct.Dihedral
open Std
variable {X Y : Type}

/-- Cardinality by matching two lists of distinct representatives. -/
theorem mapCount (f : X → Y) (l : List X) (m : List Y) (dl : l.Nodup) (dm : m.Nodup)
    (inj : ∀ x y, f x=f y → x=y)
    (cover : ∀ y, y∈m ↔ ∃ x∈l, f x=y) : l.length=m.length := by
  have d : (l.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {x y} ne e => ne (inj x y e)) dl)
  have p := (List.perm_ext_iff_of_nodup dm d).mpr (by intro y;rw [List.mem_map];exact cover y)
  simpa using p.length_eq.symm

def product (l : List X) (m : List Y) := l.flatMap fun x => m.map (Prod.mk x)
theorem productNodup {l : List X} {m : List Y} (dl : l.Nodup) (dm : m.Nodup) :
    (product l m).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun {_ _} ne h => ne (congrArg Prod.snd h)) dm)
  · apply List.Pairwise.imp _ dl
    intro a b ne x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

theorem productLength (l : List X) (m : List Y) :
    (product l m).length=l.length*m.length := by
  induction l with
  | nil => simp [product]
  | cons x l ih => unfold product at *;simp [ih,Nat.add_mul,Nat.add_comm]

def seeds (s : Bool) (n : Nat) : List (Seed s n) :=
  restrictList (fiber s n 0) (parts n)
theorem seedsAll {s : Bool} {n : Nat} (x : Seed s n) : x∈seeds s n := by
  have v := x.property
  exact List.mem_filterMap.mpr ⟨x.val,(partsEq _ _).mpr ⟨v.1,v.2.1⟩,by simp [v]⟩
theorem seedsNd (s : Bool) (n : Nat) : (seeds s n).Nodup := by
  unfold seeds restrictList
  apply List.Pairwise.filterMap _ _ (OPAC.unique _ _ _ (by omega))
  intro a b ne x e y t q
  split at e <;> split at t <;> simp_all
  grind

variable {s : Bool} {n : Nat} (h : good s n)
local notation "F" => system s n h
local notation "p₀" => modN s
local notation "J₀" => Pairing.go (J s n)

theorem partitionCount (s : Bool) (n : Nat) (h : good s n) :
    (parts n).length=(seeds s n).length*modN s := by
  let f := system s n h
  let code := fun z : Seed s n × Fin (modN s) => (f.atR z.2.val z.1).val
  have inj (x y : Seed s n × Fin (modN s)) (e : code x=code y) : x=y := by
    have t : f.atR x.2.val x.1=f.atR y.2.val y.1 := Subtype.ext e
    apply Prod.ext
    · exact (f.retract _ x.2.isLt _).symm.trans ((congrArg f.back t).trans (f.retract _ y.2.isLt _))
    · apply Fin.ext
      exact (f.index _ x.2.isLt _).symm.trans ((congrArg f.residue t).trans (f.index _ y.2.isLt _))
  rw [←List.length_finRange (n:=modN s),←productLength]
  symm
  apply mapCount code _ _ (productNodup (seedsNd _ _) (List.nodup_finRange _))
    (OPAC.unique _ _ _ (by omega)) inj
  intro y
  constructor
  · intro v
    let x : Part n := ⟨y,(partsEq _ _).mp v⟩
    let i : Fin (modN s) := ⟨f.residue x,f.bound _⟩
    exact ⟨(f.back x,i),List.mem_flatMap.mpr ⟨_,seedsAll _,List.mem_map.mpr
      ⟨i,List.mem_finRange _,rfl⟩⟩,congrArg Subtype.val (f.sectionLaw x)⟩
  · rintro ⟨z,_,rfl⟩
    exact (partsEq _ _).mpr (f.atR z.2.val z.1).property

def side (x : Seed s n) := compare x.val (J₀ x).val
theorem flipSide (x : Seed s n) : side (J₀ x)=(side x).swap := by
  unfold side;rw [seedInvolution,OrientedOrd.eq_swap]
theorem equalSide (x : Seed s n) : side x=Ordering.eq ↔ J₀ x=x := by
  rw [side,LawfulEqOrd.compare_eq_iff_eq]
  exact ⟨fun e => Subtype.ext e.symm,fun e => congrArg Subtype.val e.symm⟩

def groupOf (s : Bool) (n : Nat) (o : Ordering) :=
  (seeds s n).filter fun x => decide (side x=o)
theorem inGroup (o : Ordering) (x : Seed s n) :
    x∈groupOf s n o ↔ side x=o := by simp [groupOf,seedsAll]
theorem groupNd (s : Bool) (n : Nat) (o : Ordering) :
    (groupOf s n o).Nodup := List.Pairwise.filter _ (seedsNd _ _)

theorem twoSides (s : Bool) (n : Nat) :
    (groupOf s n .lt).length=(groupOf s n .gt).length := by
  apply mapCount (J s n).go _ _ (groupNd ..) (groupNd ..)
  · intro a b e
    simpa only [seedInvolution] using congrArg (J s n).go e
  · intro y
    constructor
    · intro w
      exact ⟨_,(inGroup _ _).mpr (by rw [flipSide,(inGroup _ _).mp w];rfl),seedInvolution y⟩
    · rintro ⟨x,u,rfl⟩
      rw [inGroup,flipSide,(inGroup _ _).mp u];rfl

theorem splitCount (s : Bool) (n : Nat) :
    (seeds s n).length=(groupOf s n .eq).length+2*(groupOf s n .lt).length := by
  rw [Nat.two_mul,←Nat.add_assoc]
  conv => rhs; rhs; rw [twoSides]
  unfold groupOf
  induction seeds s n with
  | nil => simp
  | cons x l ih => cases e : side x <;> simp [e] <;> omega

def selfCount (n : Nat) := ((parts n).filter fun x => conjugate x == x).length

theorem fixedCount (s : Bool) (n : Nat) :
    (groupOf s n .eq).length=selfCount n := by
  unfold selfCount
  apply mapCount (fun x : Seed s n => x.val) _ ((parts n).filter fun x => conjugate x == x) (groupNd ..)
    (List.Pairwise.filter _ (OPAC.unique _ _ _ (by omega))) (fun _ _ e => Subtype.ext e)
  intro y
  rw [List.mem_filter,partsEq,beq_iff_eq]
  constructor
  · rintro ⟨v,e⟩
    have r := (conjugation y v.1).2.1
    rw [e] at r
    let x : Seed s n := ⟨y,v.1,v.2,by rw [show rank y=0 by omega]⟩
    exact ⟨x,(inGroup _ _).mpr ((equalSide x).mpr (Subtype.ext e)),rfl⟩
  · rintro ⟨x,w,rfl⟩
    have q := (equalSide x).mp ((inGroup _ _).mp w)
    exact ⟨⟨x.property.1,x.property.2.1⟩,congrArg Subtype.val q⟩

def representative (x : Seed s n) := (F).atR 0 x
def chosen (x : Seed s n) := side x=Ordering.eq ∨ side x=Ordering.lt

theorem within (x : Seed s n) (y : Part n) :
    Orbit h (representative h x) y ↔ (F).back y=x ∨ (F).back y=J₀ x := by
  unfold representative
  rw [orbitIff,(F).retract _ (F).pos]

theorem canonical (y : Part n) :
    ∃ x : Seed s n, chosen x ∧ Orbit h (representative h x) y ∧
      ∀ z, chosen z → Orbit h (representative h z) y → z=x := by
  let a := (F).back y
  have choice : ∃ x : Seed s n, chosen x ∧ Orbit h (representative h x) y := by
    by_cases c : chosen a
    · exact ⟨a,c,(within h _ _).mpr (.inl rfl)⟩
    have e : side a=.gt := by unfold chosen at c;cases t : side a <;> simp_all
    exact ⟨J₀ a,.inr (by rw [flipSide,e];rfl),
      (within h _ _).mpr (.inr (seedInvolution a).symm)⟩
  obtain ⟨x,t,u⟩ := choice
  refine ⟨x,t,u,?_⟩
  intro z g v
  have q : z=x ∨ z=J₀ x := by
    rcases (within h z y).mp v with e|e <;> rcases (within h x y).mp u with r|r
    · exact .inl (e.symm.trans r)
    · exact .inr (e.symm.trans r)
    · exact .inr ((seedInvolution z).symm.trans (congrArg J₀ (e.symm.trans r)))
    · exact .inl ((seedInvolution z).symm.trans
        ((congrArg J₀ (e.symm.trans r)).trans (seedInvolution x)))
  rcases q with q|q
  · exact q
  · subst z
    rcases t with t|t
    · exact (equalSide x).mp t
    · unfold chosen at g
      rw [flipSide,t] at g
      contradiction

/-- Each representative in the first list has p elements in its orbit,
and each one in the second has 2p, via explicit two-sided maps. -/
def shortOrbit (x : Seed s n) (w : x∈groupOf s n .eq) :
    Pairing (Fin p₀) (Block h (representative h x)) := by
  apply smallBlock
  unfold Stable representative
  rw [(F).retract _ (F).pos]
  exact (equalSide x).mp ((inGroup _ _).mp w)

def longOrbit (x : Seed s n) (w : x∈groupOf s n .lt) :
    Pairing (Bool × Fin p₀) (Block h (representative h x)) := by
  apply largeBlock
  unfold Stable representative
  rw [(F).retract _ (F).pos,←equalSide,(inGroup _ _).mp w]
  decide

theorem orbitCounts (s : Bool) (n : Nat) (h : good s n) :
    (groupOf s n .eq).length=selfCount n ∧
    (groupOf s n .lt).length=((parts n).length / modN s - selfCount n)/2 ∧
    (parts n).length=(selfCount n + 2*(groupOf s n .lt).length) * modN s := by
  rw [partitionCount s n h,Nat.mul_div_cancel _ (positive s),splitCount,fixedCount]
  exact ⟨rfl,by omega,rfl⟩

theorem groupCover (x : Seed s n) :
    (chosen x ↔ x∈groupOf s n .eq ∨ x∈groupOf s n .lt) ∧
    ¬(x∈groupOf s n .eq ∧ x∈groupOf s n .lt) := by
  simp [chosen,inGroup];grind

/-- Integer powers represented by reducing the exponent at the period. -/
def power (t : Int) (x : Part n) := (F).run x (t%(p₀:Int)).toNat

theorem powerOne (x : Part n) : power h 1 x=(F).turn x := by
  have e : ((1:Int)%(p₀:Int)).toNat=1 := by cases s <;> decide
  rw [power,e];rfl

theorem powerZero (x : Part n) : power h 0 x=x := by simp [power,Frame.run]

theorem powerAdd (a b : Int) (x : Part n) : power h a (power h b x)=power h (a+b) x := by
  apply ext h
  · unfold power
    rw [(F).rankLaw,(F).rankLaw,(F).rankLaw]
    cases s <;> simp [modN] <;> omega
  · unfold power
    rw [runSeed,runSeed,runSeed]

def intAxis (s : Bool) (t : Int) := ((if s then 4*t else 3*t)%(modN s:Int)).toNat

def fixedInteger (t : Int) :
    Pairing (SelfConj n) {x : Part n // power h t (transpose x)=x} :=
  fixedBijection h (t%(p₀:Int)).toNat

theorem allIntegerAxes (t : Int) (x : SelfConj n) :
    ((fixedInteger h t).go x).val=(F).run x.val (intAxis s t) := by
  have a : intAxis s t=axis s (t%(p₀:Int)).toNat := by
    cases s <;> simp [intAxis,modN,axis] <;> omega
  rw [a]
  exact explicitRotation h _ x

#print axioms canonical
#print axioms shortOrbit
#print axioms longOrbit
#print axioms orbitCounts
#print axioms powerAdd
#print axioms allIntegerAxes
end OPAC.Port.Direct.Dihedral
