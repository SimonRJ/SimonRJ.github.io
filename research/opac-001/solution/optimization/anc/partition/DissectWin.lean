import DissectWinProof
import CrankUniform11
import CrankZero11

/-!
Remove two Euler factors and the four zero-degree factors from
Winquist's identity. The resulting support statement closes the
ordinary crank and partition congruence theorems at eleven.
-/
namespace OPAC.Crank.Op
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Win

def dif (f : S) := atom 5 0 (atom 2 0 (atom (-4) 0 (atom 3 0 f)))

theorem regroup (k : Nat) (f : S) :
    four k f = E 0 k (E 0 k (dif (W11 k f))) := by
  simp only [four,J,K,dif,W11,Int.neg_neg,←swapAtom]
  rw [swapE (-5) 0,swapE 5 0,
      swapE (-2) 0,swapE 2 0,swapE (-5) 0,swapE 5 0,
      swapE 4 0,swapE (-4) 0,swapE (-2) 0,swapE 2 0,swapE (-5) 0,swapE 5 0]

theorem removeE (j k : Nat) {f g : S} (a : low f) (b : low g)
    (h : agree k (E 0 j f) (E 0 j g)) : agree k f g := by
  induction j with
  | zero => exact h
  | succ j ih =>
    apply ih
    have e (d : Nat) : ∀ n : Int, n<d → n≤k → ∀ i, E 0 j f n i=E 0 j g n i := by
      induction d with
      | zero =>
        intro n v _ i
        rw [lowE _ _ a n (by omega),lowE _ _ b n (by omega)]
      | succ d id =>
        intro n v t i
        have x := h n t i
        rw [E,E,atom,atom,id (n-↑(j+1:Nat)) (by omega) (by omega)] at x
        omega
    exact fun n t => e (n.toNat+1) n (by omega) t

theorem Wlow (k : Nat) {f : S} (a : low f) : low (W11 k f) := by
  unfold W11;repeat' apply lowE
  exact a
theorem Wper (k : Nat) {f : S} (a : periodic 11 f) : periodic 11 (W11 k f) := by
  unfold W11;repeat' apply periodicE
  exact a

theorem winquistProduct (k : Nat) : agree k (dif (W11 k (root 11))) (reduced k) := by
  have h := winquist k
  rw [regroup] at h
  have a : low (dif (W11 k (root 11))) := by
    unfold dif
    exact lowAtom _ _ (by decide) (lowAtom _ _ (by decide)
      (lowAtom _ _ (by decide) (lowAtom _ _ (by decide) (Wlow _ (rootLow 11)))))
  have b := reducedLow k
  exact removeE k k a b (removeE k k (lowE _ _ a) (lowE _ _ b) h)
end Win

theorem support11 : Support11 := by
  intro k n le r i
  apply zeroWinquist _ _ (Win.Wper k (rootPer 11)) _ i
  intro j
  exact (Win.winquistProduct k n le j).trans (Win.vanish k n le r j)

#print axioms support11
end
end OPAC.Crank.Op

namespace OPAC.Crank
open Fibre
theorem ordinaryUniform11 (n : Nat) (h : n%11=6) (i : Int) :
    num (Tail.partEnum n) (fun x => crank x.val%11=i%11)=↑((parts n).length / 11 : Nat) :=
  crankUniform11 Op.support11 n h i

theorem ramanujan11 (n : Nat) (h : n%11=6) : (parts n).length%11=0 :=
  partitionDiv11 Op.support11 n h
#print axioms ordinaryUniform11
#print axioms ramanujan11
end OPAC.Crank
