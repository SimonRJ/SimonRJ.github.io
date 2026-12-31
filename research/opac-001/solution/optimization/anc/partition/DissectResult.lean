import DissectCombine
import MixedPhi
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

theorem pureFormula5 (m : Fin 2) (N : Int) (e : N%5=4) (i : Fin 5) :
    channel5 m N i = -diff (pure5 (m.val+1)) i.val * eulerSquare 25 (N-4) := by
  have t := five m N purePart (by simp) (by simpa [energy] using e) i
  rw [combinePure5,pureP5 N e] at t
  unfold channel5;grind
theorem pureFormula7 (m : Fin 3) (N : Int) (e : N%7=1) (i : Fin 7) :
    channel7 m N i = diff (pure7 (m.val+1)) i.val * eulerSquare 49 (N-8) := by
  have t := seven m N purePart (by simp) (by simpa [energy] using e) i
  rw [combinePure7,pureP7 N (by omega)] at t
  unfold channel7;grind

theorem mixedFormula5 (m : Fin 2) (N : Int) (i : Fin 5) :
    let r : Int := m.val+1
    N%5=(4-2*r*r)%5 →
    channel5 m N i =
     -diff (dd 5 2 (2*r)) i.val * mockPhi 5 r (N-(4-2*r*r)) (by unfold r;omega)
     + diff (pure5 r) i.val * sigma r * product 5 r (N-(4+3*r*r-5*r)) := by
  intro r e
  have h : 0<r ∧ 2*r<5 := by unfold r;omega
  have t := five m N mixed (by simp) e i
  rw [combine5 _ _ _ (.inl ⟨rfl,rfl,by omega⟩),conePhi5 _ N h,axisIdentity5 _ N h] at t
  unfold channel5
  unfold r at *
  grind

theorem mixedFormula7 (m : Fin 3) (N : Int) (i : Fin 7) :
    let r : Int := m.val+1
    N%7=(8-2*r*r)%7 →
    channel7 m N i =
     diff (cone7 r) i.val *
       (if 1<r then mockPhi 7 r (N-(8-2*r*r)) (by unfold r;omega)
        else mockJRank 7 r (N-(8-2*r*r)) (by unfold r;omega))
     + diff (axial7 r) i.val * product 7 (2*r) (N-(8+12*r*r-14*r)) := by
  intro r e
  have h : 0<r ∧ 2*r<7 := by unfold r;omega
  have t := seven m N mixed (by simp) e i
  rw [combine7 _ _ _ (.inr ⟨rfl,rfl,by omega⟩),conePhi7 _ N h,axisIdentity7 _ N h] at t
  unfold channel7
  unfold r at *
  omega

#print axioms vanishing5
#print axioms vanishing7
#print axioms pureFormula5
#print axioms pureFormula7
#print axioms mixedFormula5
#print axioms mixedFormula7
