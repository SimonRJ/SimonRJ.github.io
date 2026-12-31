import VariationPerm
import VariationSpecial
import CrankWorld

/-! Lower bounds on the permutations of actual partitions. -/
namespace OPAC.Variation.Perm
open OPAC.Fibre OPAC.Port
noncomputable section
open Classical
variable {X : Type} {A : World X} {F : Bij X X} {h : Nat} {n k : Nat}

/-- Exactly one word per orbit, starting at the unique object of
residue zero. The index bijection is indexing. -/
def Exceptions (l : Laws A h F) := count (extracted l) exceptional

def Lower (l : Laws A h F) (e : Int) :=
  (∀ b, Spread A F b → modulus h+1≤b) ∧
  (∀ b, Jumps A F b → modulus h+1≤b) ∧
  2*(modulus h-1)*((A.all.length:Int)/modulus h+e) ≤ Cost A F ∧
  (Spread A F (modulus h+1) → e ≤ Exceptions l)

theorem lower (l : Laws A h F) {xs : List Int} (e : Int) (g : Scores A=xs)
    (b : Optima (modulus h) e xs (extracted l)) : Lower l e := by
  subst xs
  obtain ⟨⟨o,m,⟨x,u,y,v,w⟩,d,a,z⟩,t,c,_⟩ := b
  rw [costWords l,Scores,List.length_map] at t
  refine ⟨?_,?_,t,fun s => c fun _ q => fromWords l s q⟩
  · intro B r
    have := fromWords l r m x u y v
    omega
  · intro B r
    have := fromJumps l r m d a
    omega

theorem rankScores (n : Nat) : Scores (Crank.rankWorld n)=(parts n).map rank :=
  List.attachWith_map_val (f:=rank) _

theorem crankScores (v : 2≤n) : Scores (Crank.ordinary v)=(parts n).map crank :=
  List.attachWith_map_val (f:=crank) _

theorem rankLower (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5))
    {F : Bij (Part n) (Part n)} (l : Laws (Crank.rankWorld n) h F) :
    Lower l (rankE (modulus h) n) := by
  apply lower l _ (rankScores n)
  apply rankOptima (k:=k) (by unfold modulus period;omega)
  · rw [←rankScores]
    exact weightList l
  · rw [fixedWords l,Crank.rankFixed]

theorem crankLower (v : 2≤n) (pos : 1≤k)
    (prog : (h=2 ∧ n=5*k+4) ∨ (h=3 ∧ n=7*k+5) ∨ (h=5 ∧ n=11*k+6))
    {F : Bij (Part n) (Part n)} (l : Laws (Crank.ordinary v) h F) :
    Lower l (crankE k) := by
  apply lower l _ (crankScores v)
  apply crankOptima pos (by unfold modulus period;omega)
  · rw [←crankScores v]
    exact weightList l
  · rw [fixedWords l,Crank.fixedCount]

#print axioms rankLower
#print axioms crankLower
end
end OPAC.Variation.Perm
