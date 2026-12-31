import VariationTable
namespace OPAC.Variation
set_option maxRecDepth 160000
set_option maxHeartbeats 160000000
def fastSelf (n : Nat) := ((parts n).filter (fun x => rank x == 0 && decide (conjugate x=x))).length
theorem fastEq (n : Nat) : Tail.s n=fastSelf n := by
  unfold Tail.s Tail.self fastSelf
  congr 1
  apply List.filter_congr
  intro x m
  have t := (conjugation x ((Port.partsEq _ _).mp m).1).2.1
  by_cases h : conjugate x=x
  · rw [h] at t
    have : rank x=0 := by omega
    simp [h,this]
  · simp [h]

theorem interior5 :
    inter 9 5 1=[2] ∧ inter 14 5 2=[3,3,3] ∧ inter 19 5 3=[3,4,10,4,3] ∧
    inter 24 5 4=[3,5,17,21,17,5,3] ∧ inter 29 5 5=[3,5,18,37,63,37,18,5,3] ∧
    inter 34 5 6=[3,5,19,45,111,138,111,45,19,5,3] := by decide +kernel

theorem interior7 : inter 12 7 1=[3] ∧ inter 19 7 2=[4,6,4] ∧
    inter 26 7 3=[4,10,28,10,4] ∧ inter 33 7 4=[4,11,51,85,51,11,4] := by decide +kernel

theorem fixed5 : Tail.s 9=2 ∧ Tail.s 14=3 ∧ Tail.s 19=6 ∧ Tail.s 24=11 ∧
    Tail.s 29=17 ∧ Tail.s 34=26 := by
  simp only [fastEq]
  decide +kernel

theorem fixed7 : Tail.s 12=3 ∧ Tail.s 19=6 ∧ Tail.s 26=12 ∧ Tail.s 33=25 := by
  simp only [fastEq]
  decide +kernel

#print axioms interior5
#print axioms interior7
#print axioms fixed5
#print axioms fixed7
end OPAC.Variation
