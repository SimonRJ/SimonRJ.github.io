import DissectCombine
namespace OPAC.Dissect
noncomputable section
open Slot
set_option maxHeartbeats 0
set_option maxRecDepth 50000

/-! Coefficient forms of the dissections with the J_r factors retained.
    The cyclic coefficient used below is [z^i]-[z^0] modulo z^p-1.
    The q-energy N is twice the exponent throughout.
    The parameter r of the paper is represented here by m.val+1. -/
def channel5 (m : Fin 2) (N : Int) (i : Fin 5) :=
  JRank 5 3 (m.val+1) N (.inl ⟨rfl,rfl,by omega⟩) i.val
def channel7 (m : Fin 3) (N : Int) (i : Fin 7) :=
  JRank 7 4 (m.val+1) N (.inr ⟨rfl,rfl,by omega⟩) i.val

theorem vanishing5 (N : Int) (e : N%5=0) (i : Fin 5) :
    channel5 0 N i=0 := by
  have t := five 0 N vanishing (by decide) (by simpa [energy] using e) i
  rw [combineZero] at t
  unfold channel5;omega
theorem vanishing7 (N : Int) (e : N%7=2) (i : Fin 7) :
    channel7 0 N i=0 := by
  have t := seven 0 N vanishing (by decide) (by simpa [energy] using e) i
  rw [combineZero] at t
  unfold channel7;omega

#print axioms vanishing5
#print axioms vanishing7
