import CrankWorld
import LocalCounts
/-!
Reflection-respecting rank-to-crank maps. The hypothesis that remains
for existence is ordinary crank equidistribution, for either crank
and either rank. Only moduli 5 and 7 are used in this file.
-/
namespace OPAC.Crank
open Port Fibre
noncomputable section

variable {s : Bool} {n : Nat}
local notation "p₀" => modN s

theorem enough (h : good s n) : 4≤n := by cases s <;> simp [good] at h <;> omega
def R (h : good s n) (modif : Bool) : World (Part n) :=
  if modif then Tail.rankWorld n (enough h) else rankWorld n
def K (h : good s n) (modif : Bool) : World (Part n) :=
  if modif then adjusted (show 2≤n by have := enough h;omega) p₀
  else ordinary (show 2≤n by have := enough h;omega)

def mean (s : Bool) (n : Nat) : Int := ((parts n).length / modN s : Nat)
def dist (s : Bool) (w : Part n → Int) (i : Int) :=
  num (Tail.partEnum n) fun x => w x % modN s=i % modN s
def uniform (s : Bool) (n : Nat) :=
  ∀ i, dist (n:=n) s (fun x => crank x.val) i=mean s n

theorem meanSeeds (h : good s n) : mean s n=(Dihedral.seeds s n).length := by
  unfold mean
  rw [Dihedral.partitionCount _ _ h]
  cases s <;> simp only [modN,↓reduceIte,Bool.false_eq_true] <;> omega

def seedTo (h : good s n) (i : Nat) (e : i<p₀) :
    Bij (Seed s n) {x : Part n // res s x=i} where
  f a := ⟨(system s n h).atR i a,(system s n h).index i e a⟩
  g x := (system s n h).back x.val
  left a := (system s n h).retract i e a
  right x := by
    apply Subtype.ext
    have g := (system s n h).sectionLaw x.val
    rw [show (system s n h).residue x.val=i from x.property] at g
    exact g

theorem rankDist (h : good s n) (i : Int) :
    dist (n:=n) s (fun x => rank x.val) i=mean s n := by
  let j := (i%p₀).toNat
  have l : j<p₀ := by cases s <;> simp [j,modN] <;> omega
  have w : (fun x : Part n => rank x.val%p₀=i%p₀)=(fun x => res s x=j) := by
    funext x
    apply propext
    cases s <;> simp [j,res,rankMod,modN] <;> omega
  unfold dist
  rw [w,←restrictSize,meanSeeds h]
  let E : Enum (Seed s n) := ⟨Dihedral.seeds s n,Dihedral.seedsNd _ _,Dihedral.seedsAll⟩
  exact congrArg Int.ofNat (equalSize E _ (seedTo h j l)).symm

theorem Rdist (h : good s n) (r : Bool) (i : Int) : dist s (R h r).wt i=mean s n := by
  cases r with
  | false => exact rankDist h i
  | true =>
    rw [←rankDist h i]
    let b : Bij (Part n) (Part n) := ⟨Modified.exchange,Modified.exchange,Modified.twice,Modified.twice⟩
    unfold dist num
    rw [changeVar (Tail.partEnum n) (Tail.partEnum n) b (fun y => ind (rank y.val%p₀=i%p₀))]
    apply byTerms
    intro x _
    have t := Modified.transport h x
    change ind (Modified.M n x.val%p₀=i%p₀)=ind (rank (Modified.exchange x).val%p₀=i%p₀)
    apply congrArg ind
    apply propext
    cases s <;> simp [Modified.modRank,rankMod,modN] at t ⊢ <;> omega

theorem Kdist (h : good s n) (k : Bool) (i : Int) :
    dist s (K h k).wt i=dist (n:=n) s (fun x => crank x.val) i := by
  cases k with
  | false => rfl
  | true =>
    apply byTerms
    intro x _
    change ind (modified p₀ x%p₀=i%p₀)=ind (crank x.val%p₀=i%p₀)
    rw [unchanged p₀ x (by have := enough h;omega)]

def centre (s : Bool) (m : Int) := (m+(modN s: Int)/2)%modN s-(modN s:Int)/2
theorem centreNeg (s : Bool) (m : Int) : centre s (-m)= -centre s m := by
  cases s <;> simp [centre,modN] <;> omega
theorem centreEq (s : Bool) (m i : Int) :
    centre s m=centre s i ↔ m%modN s=i%modN s := by
  cases s <;> simp [centre,modN] <;> omega
def balanced (s : Bool) (A : World (Part n)) : World (Part n) where
  toEnum := Tail.partEnum n
  wt x := centre s (A.wt x)
  rev := A.rev
  inv := A.inv
  flip x := by rw [A.flip,centreNeg]

theorem balancedN (s : Bool) (A : World (Part n)) (i : Int) :
    (balanced s A).n (centre s i)=dist s A.wt i := by
  apply byTerms
  intro x _
  exact congrArg ind (propext (centreEq s _ _))

theorem balancedEq (s : Bool) (A B : World (Part n)) :
    (balanced s A).n=(balanced s B).n ↔ ∀ i, dist s A.wt i=dist s B.wt i := by
  constructor
  · intro e i;rw [←balancedN,←balancedN,e]
  · intro e
    funext i
    by_cases c : centre s i=i
    · have t := e i
      rw [←balancedN,←balancedN,c] at t
      exact t
    · apply byTerms
      intro x _
      have f (z : Int) : centre s z≠i := by
        intro q
        apply c
        rw [←q]
        cases s <;> simp [centre,modN] <;> omega
      exact (no (f (A.wt x))).trans (no (f (B.wt x))).symm

theorem sameFixed (h : good s n) (r k : Bool) :
    (balanced s (R h r)).s=(balanced s (K h k)).s := by
  cases r <;> cases k <;> first
    | exact (rankFixed n).trans (fixedCount (by have := enough h;omega)).symm
    | exact (Tail.fixed n (enough h)).trans (fixedCount (by have := enough h;omega)).symm

structure Intertwines (h : good s n) (r k : Bool) extends Bij (Part n) (Part n) where
  residues : ∀ x, (K h k).wt (f x)%p₀=(R h r).wt x%p₀
  comm : ∀ x, f (transpose x)=I (by have := enough h;omega) (f x)

theorem Krev (h : good s n) (k : Bool) :
    (K h k).rev=I (show 2≤n by have := enough h;omega) := by cases k <;> rfl
theorem Rrev (h : good s n) (r : Bool) : (R h r).rev=transpose := by cases r <;> rfl

abbrev Isos (h : good s n) (r k : Bool) := World.Iso (balanced s (R h r)) (balanced s (K h k))
def equivIso (h : good s n) (r k : Bool) : Bij (Intertwines h r k) (Isos h r k) where
  f u := ⟨u.toBij,fun x => (centreEq s _ _).mpr (u.residues x),by
    intro x;change u.f ((R h r).rev x)=(K h k).rev (u.f x);rw [Rrev,Krev,u.comm]⟩
  g u := ⟨u.toBij,fun x => (centreEq s _ _).mp (u.weight x),by
    intro x;rw [←Rrev h r,←Krev h k];exact u.comm x⟩
  left _ := rfl
  right _ := rfl

theorem intertwiners (h : good s n) (r k : Bool) :
    Nonempty (Intertwines h r k) ↔ uniform s n := by
  have t : Nonempty (Intertwines h r k) ↔ Nonempty (Isos h r k) :=
    ⟨fun ⟨u⟩ => ⟨(equivIso h r k).f u⟩,fun ⟨u⟩ => ⟨(equivIso h r k).g u⟩⟩
  rw [t,World.classification,and_iff_left (sameFixed h r k),balancedEq]
  simp only [Rdist,Kdist,uniform,eq_comm]

#print axioms Rdist
#print axioms equivIso
#print axioms intertwiners
end
end OPAC.Crank
