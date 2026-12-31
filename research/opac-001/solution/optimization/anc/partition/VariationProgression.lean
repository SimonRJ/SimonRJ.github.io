import CrankSharp
import VariationFree

/-! Actual weight sets in the crank interval and repair statements.
The existence of a nonprogression orbit at a deficit requires no
constant parity hypothesis. Parity is imposed for the metric bounds. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X Y : Type} {A : World X} {B : World Y} {F : Bij X X} {h p b k n : Nat}

def Progression (A : World X) (h b : Nat) (F : Bij X X) (x : X) :=
  ∃ c : Int, ∀ m, (∃ i, A.wt (Fibre.run F.f x i)=m) ↔
    ∃ i : Idx h, c+shift h b i.val=m

def Strides (h b : Nat) :=
  (h=2 ∧ (b=1 ∨ b=2)) ∨ (h=3 ∧ b=1) ∨ (h=5 ∧ b=1)

theorem stridePeriod (r : Strides h b) (u : Advance A h b F) (x : X) (t : Nat) :
    Fibre.run F.f x t=x ↔ t%period h=0 := by
  obtain ⟨i,q⟩ := inverseAll (h:=h) (a:=b) (by unfold Strides at r;omega)
    (by unfold Strides at r;omega) (by unfold Strides at r;unfold period;omega)
  exact residuePeriod u q x t

theorem periodProgression (r : Strides h b) (u : Advance A h b F)
    (g : ∀ x, Progression A h b F x) : Fibre.Laws A h b F := by
  refine ⟨?_,stridePeriod r u,u.flip⟩
  intro x
  obtain ⟨c,z⟩ := g x
  obtain ⟨i,t⟩ := (z (A.wt x)).mp ⟨0,rfl⟩
  obtain ⟨j,w⟩ := (z (A.wt (F.f x))).mp ⟨1,rfl⟩
  have a := i.property
  have f := j.property
  have e := u.step x
  rcases r with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold shift at t w <;> unfold modulus period at e <;> unfold Fibre.width <;> omega

theorem layoutProg (d : Layout A B h b) (x : X) :
    Progression A h b (turn d.toBij) x := by
  let i := (d.f x).2
  have v (t : Nat) :
      A.wt (Fibre.run (turn d.toBij).f x t)=B.wt (d.f x).1+
          shift h b ((i.val+t)%(2*h+1)) := by
    obtain ⟨q,m⟩ := turnIndex d.toBij x t
    rw [←d.weight]
    change B.wt (d.f _).1+shift h b (d.f _).2.val=_
    rw [q,m]
  refine ⟨B.wt (d.f x).1,?_⟩
  intro m
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨⟨_,Nat.mod_lt (i.val+t) (show 0<2*h+1 by omega)⟩,(v t).symm⟩
  · rintro ⟨j,rfl⟩
    refine ⟨2*h+1-i.val+j.val,?_⟩
    rw [v,show i.val+(2*h+1-i.val+j.val)=j.val+(2*h+1) by have := i.property;omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt j.property]

theorem lawAdvance (r : Strides h b) (u : Fibre.Laws A h b F) :
    Advance A h b F := by
  refine ⟨?_,fun x => (u.2.1 x _).mpr (Nat.mod_self _),u.2.2⟩
  intro x
  have q := u.1 x
  rcases r with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold Fibre.width at q <;> unfold modulus period <;> omega

theorem crankLiteral (v : 2≤n) (r : Crank.Tail.listed p b k n) :
    (∃ F, Advance (Crank.Tail.family v p b) (p/2) b F ∧
      ∀ x, Progression (Crank.Tail.family v p b) (p/2) b F x) ↔ k≠1 := by
  have a : Strides (p/2) b := by unfold Crank.Tail.listed at r;unfold Strides;omega
  rw [←Crank.Tail.crankIntervals v r]
  constructor
  · rintro ⟨F,u,g⟩;exact ⟨F,periodProgression a u g⟩
  · intro w
    obtain ⟨f,e,_⟩ := Crank.Tail.quotientData v (p:=p) (b:=b)
      (by unfold Crank.Tail.listed at r;unfold Crank.Tail.row;omega)
    have pb : 0<(b:Int) := by unfold Strides at a;omega
    rw [actionCriterion _ _ _ pb f e] at w
    obtain ⟨Y,B,⟨d⟩⟩ := (criterion _ _ _ pb f e).mpr w
    exact ⟨turn d.toBij,lawAdvance a (turnLaws d),layoutProg d⟩

def SameClass (A : World X) (b : Nat) (F : Bij X X) :=
  ∀ x t, A.wt (Fibre.run F.f x t)%(b:Int)=A.wt x%(b:Int)

theorem strideEquiv (r : Strides h b) :
    StrideLaws A h b F ↔ Advance A h b F ∧ SameClass A b F := by
  constructor
  · intro u
    refine ⟨⟨?_,fun x => (u.per x _).mpr (Nat.mod_self _),u.flip⟩,?_⟩
    · intro x
      have e := u.step x
      rcases r with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        unfold Fibre.width at e <;> unfold modulus period <;> omega
    · intro x t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [ranSucc]
        have e := u.step (Fibre.run F.f x t)
        rcases r with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
          unfold Fibre.width at e <;> omega
  · rintro ⟨u,a⟩
    refine ⟨?_,stridePeriod r u,u.flip⟩
    intro x
    have e := u.step x
    have z : A.wt (F.f x)%(b:Int)=A.wt x%(b:Int) := a x 1
    rcases r with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      unfold modulus period at e <;> unfold Fibre.width <;> omega

def OneGap (A : World X) (h b : Nat) (F : Bij X X) :=
  ∃ x, ¬Progression A h b F x ∧ ∀ y, ¬Progression A h b F y → ∃ i, Fibre.run F.f x i=y

theorem fromOffOne (l : StrideLaws A h b F) (g : OffOne A h b F)
    (w : ∃ x, ¬Progression A h b F x) : OneGap A h b F := by
  obtain ⟨z,q⟩ := g
  obtain ⟨x,u⟩ := w
  have r (a : X) (t : ¬Progression A h b F a) : ∃ i, Fibre.run F.f z i=a := by
    apply Classical.byContradiction
    intro e
    exact t (q a (fun j h => e ⟨j,h⟩))
  refine ⟨x,u,?_⟩
  intro y t
  obtain ⟨i,rfl⟩ := r x u
  obtain ⟨j,rfl⟩ := r y t
  refine ⟨i*period h-i+j,?_⟩
  have d : i≤i*period h := by unfold period;rw [Nat.mul_succ];omega
  rw [runAdd,←runAdd F.f z i,show i+(i*period h-i)=i*period h by omega,
    (l.per z _).mpr (Nat.mul_mod_left _ _)]

def RepairLiteral (A : World X) (h b : Nat) :=
  (∀ F, Advance A h b F → ∃ x, ¬Progression A h b F x) ∧
  (∃ F, Advance A h b F ∧ SameClass A b F ∧ OneGap A h b F ∧
    Spread A F (b*(modulus h+1)) ∧ Jumps A F (b*(modulus h+1))) ∧
  (∀ F, Advance A h b F → SameClass A b F →
    ∀ B, Spread A F B ∨ Jumps A F B → b*(modulus h+1)≤B)

theorem deficitLiteral (v : 2≤n) (r : Crank.Tail.listed p b 1 n) :
    RepairLiteral (Crank.Tail.family v p b) (p/2) b := by
  have a : Strides (p/2) b := by unfold Crank.Tail.listed at r;unfold Strides;omega
  have z (F : Bij (Part n) (Part n)) (u : Advance (Crank.Tail.family v p b) (p/2) b F) :
      ∃ x, ¬Progression (Crank.Tail.family v p b) (p/2) b F x := by
    apply Classical.byContradiction
    intro e
    exact (crankLiteral v r).mp ⟨F,u,fun x => Classical.byContradiction (fun t => e ⟨x,t⟩)⟩ rfl
  obtain ⟨⟨F,l,g,s,j⟩,w⟩ := deficitRepair v r
  obtain ⟨u,c⟩ := (strideEquiv a).mp l
  exact ⟨z,⟨F,u,c,fromOffOne l g (z F u),s,j⟩,fun G t f => (w G ((strideEquiv a).mpr ⟨t,f⟩)).2⟩

#print axioms crankLiteral
#print axioms deficitLiteral
end
end OPAC.Variation.Perm
