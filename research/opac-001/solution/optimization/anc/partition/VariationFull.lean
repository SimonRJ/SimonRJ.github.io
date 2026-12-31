import VariationReverse
import RankConclusion
import CrankSharp

/-! Quantifier-complete statements for ranks and cranks. The only
hypothesis on a competitor in FreeBounds is its residue advance.
The exceptional-orbit and endpoint cost bounds include reflection. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {F : Bij X X} {h a n k : Nat} {e : Int}

def EndLower (A : World X) (h : Nat) (e : Int) (F : Bij X X) :=
  2*(modulus h-1)*((A.all.length:Int)/modulus h+e) ≤ Cost A F ∧
  (Spread A F (modulus h+1) → e≤rawExceptions A h F)

def EndSharp (A : World X) (h : Nat) (e : Int) (F : Bij X X) :=
  Spread A F (modulus h+1) ∧ Jumps A F (modulus h+1) ∧ rawExceptions A h F=e ∧
  Cost A F=2*(modulus h-1)*((A.all.length:Int)/modulus h+e)

theorem endLower (hs : h=2 ∨ h=3 ∨ h=5)
    (w : ∀ {G}, (q : Laws A h G) → Lower q e)
    (b : a=1 ∨ a=period h-1) (u : Advance A h a F) : EndLower A h e F := by
  rcases b with rfl|rfl
  · have l : Laws A h F := ⟨u.step,u.cycle,u.flip⟩
    rw [EndLower,rawIsCount l]
    exact (w l).2.2
  · have l := (inverseAdvance hs).mp u
    have t := (w l).2.2
    rw [←rawIsCount l,inverseExceptions u.cycle,inverseSpread u.cycle,inverseCost] at t
    exact t

theorem endSharp (l : Laws A h F) (v : Attains l e) (b : a=1 ∨ a=period h-1) :
    Advance A h a (power F a) ∧ EndSharp A h e (power F a) ∧
    ∀ x t, Fibre.run (power F a).f x t=x ↔ t%period h=0 := by
  refine ⟨powOne l a,?_⟩
  have z : EndSharp A h e F := by rw [EndSharp,rawIsCount l];exact v
  rcases b with rfl|rfl
  · exact ⟨z,firstPeriod l⟩
  · rw [lastPower l.cycle,EndSharp,inverseSpread l.cycle,inverseJumps,
      inverseExceptions l.cycle,inverseCost]
    exact ⟨z,inversePeriod l⟩

def AllSteps (A : World X) (h : Nat) (e : Int) :=
  FreeBounds A h ∧
  (∀ a, (a=1 ∨ a=period h-1) → ∀ {F}, Advance A h a F → EndLower A h e F) ∧
  ∃ F, Laws A h F ∧
    (∀ a, (a=1 ∨ a=period h-1) →
      Advance A h a (power F a) ∧ EndSharp A h e (power F a) ∧
      ∀ x t, Fibre.run (power F a).f x t=x ↔ t%period h=0) ∧
    (∀ a, 2≤a → a≤period h-2 → OtherSharp A h a (power F a) ∧
      ∀ x t, Fibre.run (power F a).f x t=x ↔ t%period h=0)

theorem allSteps (hs : h=2 ∨ h=3 ∨ h=5)
    (b : FreeBounds A h) (w : ∀ {G}, (q : Laws A h G) → Lower q e)
    (v : Simultaneous A h e) : AllSteps A h e := by
  obtain ⟨F,l,s,o⟩ := v
  exact ⟨b,fun _ t _ u => endLower hs w t u,F,l,fun _ t => endSharp l s t,
    fun a x y => ⟨o a x y,otherPeriod hs x y (o a x y).1⟩⟩

theorem rankAllSteps (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5)) :
    AllSteps (Crank.rankWorld n) h (rankE (modulus h) n) :=
  allSteps (by omega) (rankFree prog) (rankSharp prog).1 (rankSharp prog).2.2

theorem crankAllSteps (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6)) :
    AllSteps (Crank.ordinary v) h (crankE k) :=
  allSteps (by omega) (crankFree v prog) (crankSharp v pos prog).1 (crankSharp v pos prog).2.2

theorem sameResidues (t : Full h (Scores A)) {G : Bij X X}
    (u : Residues A h a F) (v : Residues A h a G) : F=G := by
  have j : F.f=G.f := by
    funext x
    apply faithful t
    rw [show A.wt (F.f x)=A.wt (F.f x)-A.wt x+A.wt x by omega,
        show A.wt (G.f x)=A.wt (G.f x)-A.wt x+A.wt x by omega,
        Int.add_emod,Int.add_emod (A.wt (G.f x)-A.wt x),u x,v x]
  have d : F.g=G.g := by
    funext x
    apply inject F
    rw [F.right,j,G.right]
  cases F;cases G;simp_all

def ExactBoth (A : World X) (h : Nat) (w d v : Int) :=
  (∃ F, Laws A h F) ∧ ∀ a, (a=1 ∨ a=period h-1) → ∀ {F}, Residues A h a F →
    Advance A h a F ∧ (∀ b, Spread A F b ↔ w≤b) ∧ (∀ b, Jumps A F b ↔ d≤b) ∧ Cost A F=v

theorem smallBoth {w d v : Int} (t : Full h (Scores A)) (r : ExactTable A h w d v) :
    ExactBoth A h w d v := by
  refine ⟨r.1,?_⟩
  intro a b F u
  obtain ⟨G,l⟩ := r.1
  have z := powOne l a
  rw [sameResidues t u z.step]
  refine ⟨z,?_⟩
  rcases b with rfl|rfl
  · exact r.2 G l
  · rw [lastPower l.cycle,inverseCost]
    simp only [inverseJumps,inverseSpread l.cycle]
    exact r.2 G l

set_option maxRecDepth 100000 in
theorem crankZeroBoth (prog : (h=2 ∧ n=4) ∨ (h=3 ∧ n=5) ∨ (h=5 ∧ n=6)) (v : 2≤n) :
    ExactBoth (Crank.ordinary v) h (if h=2 then 8 else if h=3 then 10 else 12)
      (if h=2 then 6 else if h=3 then 8 else 12) (if h=2 then 24 else if h=3 then 36 else 40) := by
  apply smallBoth _ (kZero prog v)
  rw [crankScores]
  rcases prog with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Full <;> decide +kernel

#print axioms rankAllSteps
#print axioms crankAllSteps
#print axioms crankZeroBoth
end
end OPAC.Variation.Perm
