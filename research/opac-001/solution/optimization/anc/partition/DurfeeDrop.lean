import DurfeeExpansion
import TailErrors
import DissectSmoothPos

/-! The first five Durfee squares together give a strict drop in the central range.
    Summing the error bounds column by column costs 12,000,000 n^4.
    The smooth estimate allows 15,000,000 n^4 in addition to one scaled unit. -/
namespace OPAC.Durfee

open PF

set_option maxHeartbeats 2000000 in
theorem smallDrop (N m : Nat) (b : 1000<N) (r : 3*m<N+3) :
    1 ≤ D 1 m (N-1) + D 2 m (N-4) + D 3 m (N-9) +
      D 4 m (N-16) + D 5 m (N-25) := by
  have h : 1000<(N:Int) := by omega
  have p := smoothPos N m h (by omega) (by omega)
  have z : 0≤(N:Int)^4 := Int.pow_nonneg (by omega)
  have e₁ := bound1 N (N-(m:Int)) h (by omega)
  have e₂ := bound2 N (N-2*(m:Int)) h (by omega)
  have e₃ := bound3 N (N-3*(m:Int)) h (by omega)
  have e₄ := bound4 N (N-4*(m:Int)) h (by omega)
  have e₅ := bound5 N (N-5*(m:Int)) h (by omega)
  simp only [scaled,Int.mul_add] at e₁ e₂ e₃ e₄ e₅
  simp only [D,D1,D2,D3,D4,D5]
  rw [show ((N-1 : Nat):Int)=(N:Int)-1 by omega]
  rw [show ((N-4 : Nat):Int)=(N:Int)-4 by omega]
  rw [show ((N-9 : Nat):Int)=(N:Int)-9 by omega]
  rw [show ((N-16 : Nat):Int)=(N:Int)-16 by omega]
  rw [show ((N-25 : Nat):Int)=(N:Int)-25 by omega]
  rw [show (N:Int)-1-m=(N:Int)-m-1 by omega]
  rw [show (N:Int)-4-m=(N:Int)-m-4 by omega]
  rw [show (N:Int)-4-2*m-1=(N:Int)-2*m-5 by omega]
  rw [show (N:Int)-9-m=(N:Int)-m-9 by omega]
  rw [show (N:Int)-9-2*m-1=(N:Int)-2*m-10 by omega]
  rw [show (N:Int)-9-3*m-3=(N:Int)-3*m-12 by omega]
  rw [show (N:Int)-16-m=(N:Int)-m-16 by omega]
  rw [show (N:Int)-16-2*m-1=(N:Int)-2*m-17 by omega]
  rw [show (N:Int)-16-3*m-3=(N:Int)-3*m-19 by omega]
  rw [show (N:Int)-16-4*m-6=(N:Int)-4*m-22 by omega]
  rw [show (N:Int)-25-m=(N:Int)-m-25 by omega]
  rw [show (N:Int)-25-2*m-1=(N:Int)-2*m-26 by omega]
  rw [show (N:Int)-25-3*m-3=(N:Int)-3*m-28 by omega]
  rw [show (N:Int)-25-4*m-6=(N:Int)-4*m-31 by omega]
  rw [show (N:Int)-25-5*m-10=(N:Int)-5*m-35 by omega]
  omega

#print axioms smallDrop

end OPAC.Durfee
