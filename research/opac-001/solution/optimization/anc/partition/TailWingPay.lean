import TailWingPoly
import DurfeeTiny

/-! The loss estimate needed for the first five squares at ranks
two and three. All coefficients in N−111 below are positive. -/
namespace OPAC.Tail.Wing
open OPAC.Durfee.PF (scaled smoothRaw)

def fee (n : Int) := 2*scaled+
  43893964800*(n+4)^0+10973491200*(n+4)^1+914457600*(n+4)^2+38102400*(n+4)^3+952560*(n+4)^4+15876*(n+4)^5

def smallSelf (N : Nat) : Int :=
  B 1 ((N:Int)-1)+
  B 2 ((N:Int)-4)+
  B 3 ((N:Int)-9)+
  B 4 ((N:Int)-16)+
  B 5 ((N:Int)-25)+
  B 6 ((N:Int)-36)

theorem smallSelfFee (N : Nat) (h : 111≤N) : scaled*(2+smallSelf N)≤fee N := by
  have b1 : 1*B 1 ((N:Int)-1) ≤ ((N:Int)+4)^0 :=
    bTiny N 1 h (by decide) (by decide)
  have b2 : 4*B 2 ((N:Int)-4) ≤ ((N:Int)+4)^1 :=
    bTiny N 2 h (by decide) (by decide)
  have b3 : 48*B 3 ((N:Int)-9) ≤ ((N:Int)+4)^2 :=
    bTiny N 3 h (by decide) (by decide)
  have b4 : 1152*B 4 ((N:Int)-16) ≤ ((N:Int)+4)^3 :=
    bTiny N 4 h (by decide) (by decide)
  have b5 : 46080*B 5 ((N:Int)-25) ≤ ((N:Int)+4)^4 :=
    bTiny N 5 h (by decide) (by decide)
  have b6 : 2764800*B 6 ((N:Int)-36) ≤ ((N:Int)+4)^5 :=
    bTiny N 6 h (by decide) (by decide)
  unfold fee smallSelf scaled
  omega

set_option maxHeartbeats 2000000 in
theorem pay (n : Int) (m : Nat) (hi : 111≤n) (u : m=2 ∨ m=3) : fee n ≤ net n m := by
  have a : 0≤n-111 := by omega
  rcases u with rfl|rfl
  · have e : net n 2-fee n=((((((2100*(n-111)+1256724)*(n-111)+306616290)*(n-111)+38613675600)*(n-111)+2596165976550)*(n-111)+84820032844200)*(n-111)+938888154279250) := by
      simp only [net,fee,smoothRaw,scaled]
      grind
    change fee n ≤ net n 2
    apply Int.le_of_sub_nonneg
    rw [e]
    repeat' first | exact a | apply Int.add_nonneg | apply Int.mul_nonneg | decide
  · have e : net n 3-fee n=((((((2940*(n-111)+1765764)*(n-111)+435360150)*(n-111)+56019693600)*(n-111)+3923875326930)*(n-111)+139038129017280)*(n-111)+1865639120046542) := by
      simp only [net,fee,smoothRaw,scaled]
      grind
    change fee n ≤ net n 3
    apply Int.le_of_sub_nonneg
    rw [e]
    repeat' first | exact a | apply Int.add_nonneg | apply Int.mul_nonneg | decide

theorem surplusFive (N m : Nat) (h : 111≤N) (u : m=2 ∨ m=3) :
    2+smallSelf N ≤ firstFive N m := by
  have p := pay N m (by omega) u
  have t := shortPoly N m h u
  have b := smallSelfFee N h
  exact Int.le_of_mul_le_mul_left (Int.le_trans b (Int.le_trans p t)) (by decide)

#print axioms surplusFive
end OPAC.Tail.Wing
