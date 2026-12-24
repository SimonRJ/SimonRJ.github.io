import DirectMain

/-!
Reflection fixed points and dihedral orbits for the rank action.
All maps use the actual cycles on unlabelled partitions.
-/
namespace OPAC.Port.Direct.Dihedral
variable {s : Bool} {n : Nat} (h : good s n)
local notation "F" => system s n h
local notation "p₀" => modN s
local notation "J₀" => Pairing.go (J s n)

/-- Rank residue on the axis of the reflection turn^k after transpose. -/
def axis (s : Bool) (k : Nat) : Nat := if s then (4*k)%7 else (3*k)%5

theorem axisBound (s : Bool) (k : Nat) : axis s k < modN s := by
  cases s <;> simp [axis,modN] <;> omega

theorem axisUnique (k r : Nat) (b : r < p₀) :
    (p₀-r+k)%p₀ = r ↔ r = axis s k := by
  cases s <;> simp [axis,modN] at * <;> omega

theorem seedInvolution (a : Seed s n) : J₀ (J₀ a)=a :=
  Subtype.ext (conjugation _ a.property.1).2.2.2

theorem ext (x y : Part n) (r : (F).residue x=(F).residue y)
    (b : (F).back x=(F).back y) : x=y := by
  exact ((F).sectionLaw x).symm.trans (by rw [r,b,(F).sectionLaw])

def reflection (k : Nat) (x : Part n) := (F).run (transpose x) k

theorem transCoordinates (x : Part n) :
    (F).residue (transpose x)=(p₀-(F).residue x)%p₀ ∧
    (F).back (transpose x)=J₀ ((F).back x) := by
  have a := reflectLaw h _ ((F).bound x) ((F).back x)
  rw [(F).sectionLaw] at a
  rw [a,(F).index _ (Nat.mod_lt _ (F).pos),(F).retract _ (Nat.mod_lt _ (F).pos)]
  exact ⟨rfl,rfl⟩

theorem runSeed (x : Part n) (k : Nat) : (F).back ((F).run x k)=(F).back x := by
  rw [(F).orbit,(F).retract _ (Nat.mod_lt _ (F).pos)]

theorem coordinates (k : Nat) (x : Part n) :
    (F).residue (reflection h k x)=(p₀-(F).residue x+k)%p₀ ∧
    (F).back (reflection h k x)=J₀ ((F).back x) := by
  unfold reflection
  rw [(F).rankLaw,runSeed,(transCoordinates h x).1,Nat.mod_add_mod]
  exact ⟨rfl,(transCoordinates h x).2⟩

theorem involution (k : Nat) (x : Part n) :
    reflection h k (reflection h k x)=x := by
  apply ext h
  · rw [(coordinates h k _).1,(coordinates h k _).1]
    have a := (F).bound x
    cases s <;> simp only [modN,↓reduceIte,Bool.false_eq_true] at a ⊢ <;> omega
  · rw [(coordinates h k _).2,(coordinates h k _).2,seedInvolution]

theorem fixedIff (k : Nat) (x : Part n) :
    reflection h k x=x ↔ (F).residue x=axis s k ∧ J₀ ((F).back x)=(F).back x := by
  rw [←axisUnique k _ ((F).bound x),←(coordinates h k x).1,←(coordinates h k x).2]
  exact ⟨fun g => by rw [g]; exact ⟨rfl,rfl⟩,fun g => ext h _ _ g.1 g.2⟩

abbrev Fixed (k : Nat) := {x : Part n // reflection h k x=x}
abbrev SelfConj (n : Nat) := {x : Part n // transpose x=x}

/-- Transport fixed points of one reflection to those of any other
by changing the residue coordinate and keeping the seed. -/
def transportFixed (j k : Nat) (x : Fixed h j) : Fixed h k :=
  ⟨(F).atR (axis s k) ((F).back x.val),by
    apply (fixedIff h k _).mpr
    rw [(F).index _ (axisBound s k),(F).retract _ (axisBound s k)]
    exact ⟨rfl,((fixedIff h j _).mp x.property).2⟩⟩

theorem transportInverse (j k : Nat) (x : Fixed h j) :
    transportFixed h k j (transportFixed h j k x)=x := by
  apply Subtype.ext
  change (F).atR (axis s j) ((F).back ((F).atR (axis s k) ((F).back x.val)))=x.val
  rw [(F).retract _ (axisBound s k),←((fixedIff h j _).mp x.property).1,(F).sectionLaw]

def fixedBijection (k : Nat) : Pairing (SelfConj n) (Fixed h k) :=
  ⟨transportFixed h 0 k,transportFixed h k 0,
    transportInverse h 0 k,transportInverse h k 0⟩


/-- Closure under the two generators, starting at x. -/
inductive Orbit (x : Part n) : Part n → Prop
| start : Orbit x x
| turn {y} : Orbit x y → Orbit x ((F).turn y)
| mirror {y} : Orbit x y → Orbit x (transpose y)

theorem reachRotation {x y : Part n} (r : Orbit h x y) (k : Nat) :
    Orbit h x ((F).run y k) := by
  induction k with
  | zero => exact r
  | succ k ih => exact ih.turn

theorem rotationIff (x y : Part n) :
    (∃ k : Nat, (F).run x k=y) ↔ (F).back y=(F).back x := by
  constructor
  · rintro ⟨k,rfl⟩; exact runSeed h x k
  · intro q
    refine ⟨(p₀-(F).residue x)+(F).residue y,ext h _ _ ?_ ((runSeed h x _).trans q.symm)⟩
    have a := (F).bound x
    rw [(F).rankLaw,←Nat.add_assoc,
      show (F).residue x + (p₀ - (F).residue x)=p₀ by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt ((F).bound y)]

theorem orbitIff (x y : Part n) : Orbit h x y ↔
    (F).back y=(F).back x ∨ (F).back y=J₀ ((F).back x) := by
  constructor
  · intro u
    induction u with
    | start => exact .inl rfl
    | @turn y _ ih => rw [show (F).back ((F).turn y)=(F).back y from runSeed h y 1];exact ih
    | @mirror y _ ih =>
      rw [(transCoordinates h y).2]
      rcases ih with e|e
      · exact .inr (congrArg J₀ e)
      · rw [e,seedInvolution];exact .inl rfl
  · rintro (u|u)
    · obtain ⟨k,e⟩ := (rotationIff h x y).mpr u
      rw [←e];exact reachRotation h .start k
    · rw [←(transCoordinates h x).2] at u
      obtain ⟨k,e⟩ := (rotationIff h (transpose x) y).mpr u
      rw [←e];exact reachRotation h (.mirror .start) k

def Stable (x : Part n) := J₀ ((F).back x)=(F).back x

theorem stableIff (x : Part n) :
    Stable h x ↔ ∃ k : Nat, (F).run x k=transpose x := by
  rw [rotationIff,(transCoordinates h x).2];exact Iff.rfl

/-- A rotation cycle invariant under transpose has exactly one fixed
point of each reflection. All other dihedral orbits have none. -/
theorem axisPoint (x y : Part n) (k : Nat) :
    Orbit h x y ∧ reflection h k y=y ↔
      Stable h x ∧ y=(F).atR (axis s k) ((F).back x) := by
  rw [orbitIff,fixedIff]
  constructor
  · rintro ⟨q,r,b⟩
    have u : (F).back y=(F).back x := by
      rcases q with e|e
      · exact e
      · rw [e,seedInvolution] at b;exact e.trans b.symm
    rw [u] at b
    exact ⟨b,((F).sectionLaw y).symm.trans (by rw [r,u])⟩
  · rintro ⟨a,rfl⟩
    rw [(F).retract _ (axisBound s k),(F).index _ (axisBound s k)]
    exact ⟨.inl rfl,rfl,a⟩

abbrev Block (x : Part n) := {y // Orbit h x y}

def smallBlock (x : Part n) (c : Stable h x) : Pairing (Fin p₀) (Block h x) where
  go i := ⟨(F).atR i.val ((F).back x),
    (orbitIff h _ _).mpr (.inl ((F).retract _ i.isLt _))⟩
  undo y := ⟨(F).residue y.val,(F).bound _⟩
  left i := Fin.ext ((F).index _ i.isLt _)
  right y := by
    apply Subtype.ext
    have a : (F).back y.val=(F).back x :=
      ((orbitIff h _ _).mp y.property).elim id (fun z => z.trans c)
    exact (show (F).atR ((F).residue y.val) ((F).back x)=y.val by
      rw [←a,(F).sectionLaw])

def pickSeed (x : Part n) (b : Bool) := if b then J₀ ((F).back x) else (F).back x

def largeBlock (x : Part n) (c : ¬Stable h x) :
    Pairing (Bool × Fin p₀) (Block h x) where
  go i := ⟨(F).atR i.2.val (pickSeed h x i.1),by
    apply (orbitIff h _ _).mpr
    rw [(F).retract _ i.2.isLt]
    unfold pickSeed;split
    · exact .inr rfl
    · exact .inl rfl⟩
  undo y := (decide ((F).back y.val≠(F).back x),⟨(F).residue y.val,(F).bound _⟩)
  left i := by
    apply Prod.ext
    · change decide ((F).back ((F).atR i.2.val (pickSeed h x i.1))≠(F).back x)=i.1
      rw [(F).retract _ i.2.isLt]
      unfold Stable at c
      cases e : i.1 <;> simp [pickSeed,c]
    · exact Fin.ext ((F).index _ i.2.isLt _)
  right y := by
    apply Subtype.ext
    have e : pickSeed h x (decide ((F).back y.val≠(F).back x))=(F).back y.val := by
      unfold pickSeed
      rcases (orbitIff h _ _).mp y.property with z|z
      · simp [z]
      · unfold Stable at c; simp [z,c]
    exact (show (F).atR ((F).residue y.val)
      (pickSeed h x (decide ((F).back y.val≠(F).back x)))=y.val by
      rw [e,(F).sectionLaw])

theorem explicitRotation (k : Nat) (x : SelfConj n) :
    ((fixedBijection h k).go x).val=(F).run x.val (axis s k) := by
  have e := ((fixedIff h 0 x.val).mp x.property).1
  have z : axis s 0 = 0 := by cases s <;> decide
  rw [(F).orbit,e,z,Nat.zero_add,Nat.mod_eq_of_lt (axisBound s k)]
  rfl

theorem fiveAxis (m k : Nat) (x : Part (5*m+4))
    (u : (fiveCycle m).run (transpose x) k=x) : rankMod 5 x.val=(3*k)%5 :=
  ((fixedIff (s:=false) (n:=5*m+4) (by simp [good]) k x).mp u).1

theorem sevenAxis (m k : Nat) (x : Part (7*m+5))
    (u : (sevenCycle m).run (transpose x) k=x) : rankMod 7 x.val=(4*k)%7 :=
  ((fixedIff (s:=true) (n:=7*m+5) (by simp [good]) k x).mp u).1

#print axioms explicitRotation
#print axioms fiveAxis
#print axioms sevenAxis
#print axioms fixedBijection
#print axioms involution
#print axioms axisPoint
#print axioms smallBlock
#print axioms largeBlock

end OPAC.Port.Direct.Dihedral
