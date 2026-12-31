import CoreParity
import CrankQuotient
namespace OPAC.Crank.Op
open Dissect (sigma)
noncomputable section

theorem DDswap (z a : Int) (k t : Nat) (f : S) :
    D z k (D a t f) = D a t (D z k f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [D,D,ih,Dswap]

theorem plusUniform (k : Nat) (r : (k:Int)%5=4) (i : Int) :
    plus5 (C 10 k) k i = plus5 (C 10 k) k (i-1) := by
  have off : ∀ n : Int, n≠0 → ∀ j, plus5 (root 10) n j=0 := by
    intro n a j; simp [plus5,rootOff 10 n a]
  have a : ∀ n : Int, n≤k → n%5=4 → ∀ j, atom 1 0 (prod5 k (plus5 (C 10 k))) n j=0 := by
    intro n l m j
    have g := (((plusGenerating k).prod (-2) k).prod 2 k).prod 0 k
    rw [atom,Int.sub_zero,prod5,g n l,g n l]
    exact Int.sub_eq_zero.mpr (support5 k _ (plusLow (rootLow 10)) (plusPer (rootPer 10)) off n l m j)
  have t := clear5 k _ (plusLow (Clow 10 k)) (plusPer (Cper 10 k)) a k (by omega) r i
  rwa [atom,Int.sub_zero,Int.sub_eq_zero] at t

theorem minusUniform (k : Nat) (r : (k:Int)%5=4) (i : Int) :
    minus5 (C 10 k) k i = minus5 (C 10 k) k (i-1) := by
  have off : ∀ n : Int, n≠0 → ∀ j, minus5 (root 10) n j=0 := by
    intro n a j; simp [minus5,twist,atom,rootOff 10 n a]
  have a : ∀ n : Int, n≤k → n%5=4 → ∀ j, atom 1 0 (allD k (minus5 (C 10 k))) n j=0 := by
    intro n l m j
    have g := (((minusGenerating k).doubled (-1) k).doubled 1 k).doubled 0 k
    have b : allD k (minus5 (C 10 k)) =
        D 0 k (D 1 k (D (-1) k (D 2 k (D (-2) k (minus5 (C 10 k)))))) := by
      rw [allD,DDswap (-2) 1,DDswap (-2) (-1),DDswap 2 1,DDswap 2 (-1)]
    rw [atom,Int.sub_zero,b,g n l,g n l]
    exact Int.sub_eq_zero.mpr
      (doubledSupport k _ (minusLow (rootLow 10)) (minusPer (rootPer 10)) off n l m j)
  have t := clearD k _ (minusLow (Clow 10 k)) (minusPer (Cper 10 k)) a k (by omega) r i
  rwa [atom,Int.sub_zero,Int.sub_eq_zero] at t

theorem ten (k : Nat) (r : (k:Int)%5=4) (i : Int) :
    C 10 k k i=C 10 k k (i+2) := by
  have p := (plusUniform k r (i+2)).trans (plusUniform k r (i+2-1))
  have q := (minusUniform k r (i+2)).trans (minusUniform k r (i+2-1))
  simp only [plus5,minus5,twist,atom,Int.sub_zero,show i+2-1-1=i by omega,
    show sigma (i+2)=sigma i by unfold sigma;rw [Int.add_emod_right]] at p q
  unfold sigma at q
  split at q <;> simp only [Int.one_mul,Int.neg_mul] at q <;> omega

#print axioms ten
end
end OPAC.Crank.Op

namespace OPAC.Crank.Tail
open Fibre

theorem shiftTwo {n : Nat} (v : 2≤n) (hn : n%5=4) : uniformStep (ordinary v) 10 2 := by
  intro i
  have h := Op.ten n (by omega) i
  rw [Op.literalAt 10 n v,Op.literalAt 10 n v] at h
  exact h
#print axioms shiftTwo
end OPAC.Crank.Tail
