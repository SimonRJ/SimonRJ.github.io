import VariationFree

/-! Reversing a reversible action preserves every measurement, including
the number of nonconsecutive orbits. The inverse is the last power. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {F : Bij X X} {h : Nat}

theorem lastPower (c : ∀ x, Fibre.run F.f x (period h)=x) :
    power F (period h-1)=F.symm := by
  have ef : (power F (period h-1)).f=F.symm.f := by
    funext x
    apply inject F
    change F.f (Fibre.run F.f x (period h-1))=F.f (F.g x)
    rw [←ranSucc F.f x,show period h-1+1=period h by unfold period;omega,c,F.right]
  have eg : (power F (period h-1)).g=F.symm.g := by
    funext x
    apply inject F.symm
    rw [←ef,(power F (period h-1)).right,ef,F.symm.right]
  generalize power F (period h-1)=P at ef eg ⊢
  generalize F.symm=Q at ef eg ⊢
  cases P;cases Q
  simp_all

theorem inverseCycle (c : ∀ x, Fibre.run F.f x (period h)=x) (x : X) :
    Fibre.run F.symm.f x (period h)=x := by
  have t : Fibre.run F.g (Fibre.run F.f x (period h)) (period h)=x :=
    (power F (period h)).left x
  rw [c] at t
  exact t

theorem inverseAdvance (hs : h=2 ∨ h=3 ∨ h=5) :
    Advance A h (period h-1) F ↔ Laws A h F.symm := by
  constructor
  · intro u
    have z := powLaw u (period h-1)
    rw [lastPower u.cycle] at z
    refine ⟨fun x => (z.step x).trans ?_,z.cycle,z.flip⟩
    rcases hs with rfl|rfl|rfl <;> decide
  · intro l
    have t := powOne l (period h-1)
    rw [lastPower l.cycle] at t
    exact t

theorem inverseCost (A : World X) (F : Bij X X) : Cost A F.symm=Cost A F := by
  unfold Cost
  rw [changeVar A.toEnum A.toEnum F]
  apply byTerms
  intro x _
  change ((A.wt (F.g (F.f x))-A.wt (F.f x)).natAbs:Int)=_
  rw [F.left];omega

theorem inverseJumps (A : World X) (F : Bij X X) (b : Int) : Jumps A F.symm b ↔ Jumps A F b := by
  constructor
  · intro u x
    have v : ((A.wt (F.g (F.f x))-A.wt (F.f x)).natAbs:Int)≤b := u (F.f x)
    rw [F.left] at v
    omega
  · intro u x
    change ((A.wt (F.g x)-A.wt x).natAbs:Int)≤b
    have v := u (F.g x)
    rw [F.right] at v
    omega

theorem spreadBack (c : ∀ x, Fibre.run F.f x (period h)=x) {b : Int} (u : Spread A F b) :
    Spread A F.symm b := by
  rw [←lastPower c]
  intro x i
  rw [powRun]
  exact u x _

theorem inverseSpread (c : ∀ x, Fibre.run F.f x (period h)=x) (b : Int) :
    Spread A F.symm b ↔ Spread A F b :=
  ⟨spreadBack (inverseCycle c),spreadBack c⟩

def rawExceptions (A : World X) (h : Nat) (F : Bij X X) : Int :=
  Fibre.total (roots A h).all (fun x =>
    let w := startWord A F x.val (period h)
    if ∀ i∈w, ∀ j∈w, j-i≤modulus h-1 then 0 else 1)

theorem rawIsCount (l : Laws A h F) : rawExceptions A h F=Exceptions l := by
  unfold rawExceptions Exceptions count extracted Fibre.total
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,exceptional,Fits,atRoot]
  grind

theorem startBack (c : ∀ x, Fibre.run F.f x (period h)=x) (x : X) (m : Int)
    (t : m∈startWord A F x (period h)) : m∈startWord A F.symm x (period h) := by
  obtain ⟨i,u,rfl⟩ := (starts _ _ _ _ _).mp t
  rw [starts]
  by_cases e : i=0
  · subst i;exact ⟨0,u,rfl⟩
  refine ⟨period h-i,by omega,?_⟩
  have z : Fibre.run F.f (Fibre.run F.f x i) (period h-i)=x := by
    rw [←runAdd,show i+(period h-i)=period h by omega,c]
  have w : Fibre.run F.g (Fibre.run F.f (Fibre.run F.f x i) (period h-i)) (period h-i)=
      Fibre.run F.f x i := (power F (period h-i)).left _
  rw [z] at w
  exact congrArg A.wt w

theorem inverseExceptions (c : ∀ x, Fibre.run F.f x (period h)=x) :
    rawExceptions A h F.symm=rawExceptions A h F := by
  apply byTerms
  intro x _
  let u := startWord A F x.val (period h)
  let v := startWord A F.symm x.val (period h)
  have w (m : Int) : m∈v ↔ m∈u := ⟨startBack (inverseCycle c) _ _,startBack c _ _⟩
  dsimp only
  simp only [show ∀ i, i∈startWord A F.symm x.val (period h) ↔
    i∈startWord A F x.val (period h) from w]

theorem inversePeriod (l : Laws A h F) (x : X) (t : Nat) :
    Fibre.run F.symm.f x t=x ↔ t%period h=0 := by
  rw [←firstPeriod l x t]
  have v : Fibre.run F.g (Fibre.run F.f x t) t=x := (power F t).left x
  have w : Fibre.run F.f (Fibre.run F.g x t) t=x := (power F t).right x
  constructor
  · intro e
    change Fibre.run F.g x t=x at e
    rw [e] at w;exact w
  · intro e
    rw [e] at v;exact v

#print axioms inverseAdvance
#print axioms inverseExceptions
#print axioms inversePeriod
end
end OPAC.Variation.Perm
