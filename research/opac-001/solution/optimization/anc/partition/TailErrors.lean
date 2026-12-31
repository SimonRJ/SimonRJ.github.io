import TailCertificates
import TailEnvelope
import DissectSmooth

/-! Each square size contributes an exact periodic polynomial.
The following bounds collect the polynomial terms at fixed pole
index i and absorb all periodic errors into a multiple of n^4. -/
namespace OPAC.Durfee.PF
set_option maxHeartbeats 2000000

theorem raw1 (v : Int) : smoothRaw 1 v =
    evalRows 1 poly11 (v-1)+evalRows 1 poly21 (v-4)+evalRows 1 poly31 (v-9)+evalRows 1 poly41 (v-16)+evalRows 1 poly51 (v-25) := by
  simp [smoothRaw,poly11,poly21,poly31,poly41,poly51,evalRows,atResidue,Int.emod_one]
  grind

theorem bound1 (n v : Int) (h : 1000<n) (r : v≤n) :
    smooth 1 v - 5000000*n^4 ≤ scaled*(Y 1 1 (v-1)+Y 2 1 (v-4)+Y 3 1 (v-9)+Y 4 1 (v-16)+Y 5 1 (v-25)) := by
  have z : 0≤n^4 := Int.pow_nonneg (by omega)
  rw [smooth]
  split
  · rw [Ylow 1 1 (v-1) (by omega),Ylow 2 1 (v-4) (by omega),Ylow 3 1 (v-9) (by omega),Ylow 4 1 (v-16) (by omega),Ylow 5 1 (v-25) (by omega)]
    omega
  · rw [raw1]
    have b1 := approx (B:=1000000) check11 (by decide +kernel) n (v-1) h (by omega) (by omega)
    have b2 := approx (B:=1000000) check21 (by decide +kernel) n (v-4) h (by omega) (by omega)
    have b3 := approx (B:=1000000) check31 (by decide +kernel) n (v-9) h (by omega) (by omega)
    have b4 := approx (B:=1000000) check41 (by decide +kernel) n (v-16) h (by omega) (by omega)
    have b5 := approx (B:=1000000) check51 (by decide +kernel) n (v-25) h (by omega) (by omega)
    simp only [Int.mul_add] at *
    omega

theorem raw2 (v : Int) : smoothRaw 2 v =
    evalRows 1 poly22 (v-5)+evalRows 1 poly32 (v-10)+evalRows 1 poly42 (v-17)+evalRows 1 poly52 (v-26) := by
  simp [smoothRaw,poly22,poly32,poly42,poly52,evalRows,atResidue,Int.emod_one]
  grind

theorem bound2 (n v : Int) (h : 1000<n) (r : v≤n) :
    -smooth 2 v - 1000000*n^4 ≤ -(scaled*(Y 2 2 (v-5)+Y 3 2 (v-10)+Y 4 2 (v-17)+Y 5 2 (v-26))) := by
  have z : 0≤n^4 := Int.pow_nonneg (by omega)
  rw [smooth]
  split
  · rw [Ylow 2 2 (v-5) (by omega),Ylow 3 2 (v-10) (by omega),Ylow 4 2 (v-17) (by omega),Ylow 5 2 (v-26) (by omega)]
    omega
  · rw [raw2]
    have b2 := approx (B:=200000) check22 (by decide +kernel) n (v-5) h (by omega) (by omega)
    have b3 := approx (B:=200000) check32 (by decide +kernel) n (v-10) h (by omega) (by omega)
    have b4 := approx (B:=200000) check42 (by decide +kernel) n (v-17) h (by omega) (by omega)
    have b5 := approx (B:=200000) check52 (by decide +kernel) n (v-26) h (by omega) (by omega)
    simp only [Int.mul_add] at *
    omega

theorem raw3 (v : Int) : smoothRaw 3 v =
    evalRows 1 poly33 (v-12)+evalRows 1 poly43 (v-19)+evalRows 1 poly53 (v-28) := by
  simp [smoothRaw,poly33,poly43,poly53,evalRows,atResidue,Int.emod_one]
  grind

theorem bound3 (n v : Int) (h : 1000<n) (r : v≤n) :
    smooth 3 v - 4000000*n^4 ≤ scaled*(Y 3 3 (v-12)+Y 4 3 (v-19)+Y 5 3 (v-28)) := by
  have z : 0≤n^4 := Int.pow_nonneg (by omega)
  rw [smooth]
  split
  · rw [Ylow 3 3 (v-12) (by omega),Ylow 4 3 (v-19) (by omega),Ylow 5 3 (v-28) (by omega)]
    omega
  · rw [raw3]
    have b3 := approx (B:=1000000) check33 (by decide +kernel) n (v-12) h (by omega) (by omega)
    have b4 := approx (B:=1000000) check43 (by decide +kernel) n (v-19) h (by omega) (by omega)
    have b5 := approx (B:=1000000) check53 (by decide +kernel) n (v-28) h (by omega) (by omega)
    simp only [Int.mul_add] at *
    omega

theorem raw4 (v : Int) : smoothRaw 4 v =
    evalRows 1 poly44 (v-22)+evalRows 1 poly54 (v-31) := by
  simp [smoothRaw,poly44,poly54,evalRows,atResidue,Int.emod_one]
  grind

theorem bound4 (n v : Int) (h : 1000<n) (r : v≤n) :
    -smooth 4 v - 1000000*n^4 ≤ -(scaled*(Y 4 4 (v-22)+Y 5 4 (v-31))) := by
  have z : 0≤n^4 := Int.pow_nonneg (by omega)
  rw [smooth]
  split
  · rw [Ylow 4 4 (v-22) (by omega),Ylow 5 4 (v-31) (by omega)]
    omega
  · rw [raw4]
    have b4 := approx (B:=200000) check44 (by decide +kernel) n (v-22) h (by omega) (by omega)
    have b5 := approx (B:=200000) check54 (by decide +kernel) n (v-31) h (by omega) (by omega)
    simp only [Int.mul_add] at *
    omega

theorem raw5 (v : Int) : smoothRaw 5 v =
    evalRows 1 poly55 (v-35) := by
  simp [smoothRaw,poly55,evalRows,atResidue,Int.emod_one]
  grind

theorem bound5 (n v : Int) (h : 1000<n) (r : v≤n) :
    smooth 5 v - 1000000*n^4 ≤ scaled*(Y 5 5 (v-35)) := by
  have z : 0≤n^4 := Int.pow_nonneg (by omega)
  rw [smooth]
  split
  · rw [Ylow 5 5 (v-35) (by omega)]
    omega
  · rw [raw5]
    have b5 := approx (B:=1000000) check55 (by decide +kernel) n (v-35) h (by omega) (by omega)
    omega

#print axioms bound1
#print axioms bound2
#print axioms bound3
#print axioms bound4
#print axioms bound5
end OPAC.Durfee.PF
