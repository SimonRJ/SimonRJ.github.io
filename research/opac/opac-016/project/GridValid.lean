import Grid
import TailRanges
namespace Grid
open Horner TailData TailDrop
set_option maxHeartbeats 3000000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def offset (h a b c : ℤ) (r : Record) (y : F) : F :=
  r.g*h + r.e*(y-threshold-(a+b*((D:F)*y)+c*((D:F)*y)^2)/(6*(D:F)^2))

theorem pen_ok (r : Record) (y : F) (m h a b c : ℤ)
    (q : 0 ≤ eval ((D:F)*y) (pen r m h a b c)) :
    (y-m/(D:F))*poly 8 r.cs y ≤ offset h a b c r y := by
  let z : F := 6*(D:F)^2*(S:F)*10^12
  have hz : 0 < z := by unfold z S D;norm_num
  have e : eval ((D:F)*y) (pen r m h a b c) =
      z * (offset h a b c r y - (y-m/(D:F))*poly 8 r.cs y) := by
    unfold pen offset z
    rw [eval_three,eval_linear,base_eval]
    unfold Record.g Record.e threshold
    have lc : L=281280512 := by decide
    rw [lc]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_neg,
      Int.cast_ofNat,Int.cast_natCast]
    unfold D
    push_cast
    ring
  rw [e] at q
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right q hz)

theorem before_ok (r : Record) (y : F) (m : ℤ)
    (q : 0 ≤ eval ((D:F)*y) (before r m)) :
    (y-m/(D:F))*poly 8 r.cs y ≤ r.g*(0:F)+r.e*(y-threshold-0) := by
  simpa [offset] using pen_ok r y m 0 0 0 0 q

theorem line_ok (r : Record) (y : F) (m h a : ℤ)
    (x : F) (e : (a:F)=D*x)
    (q : 0 ≤ eval ((D:F)*y) (line r m h a)) :
    (y-m/(D:F))*poly 8 r.cs y ≤ r.g*(h:F)+
      r.e*(y-threshold-(2*(x+137/1000)/(3/5)-1)*(y-x)) := by
  apply le_trans (pen_ok r y m h (-20*(a-f)*a) (20*(a-f)) 0 q)
  apply le_of_eq
  unfold offset
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_neg,
      Int.cast_ofNat,Int.cast_natCast,e]
  have fc : f=32047104 := by decide
  rw [fc]
  unfold D;push_cast;ring

theorem quad_ok (r : Record) (y : F) (m h : ℤ)
    (q : 0 ≤ eval ((D:F)*y) (quad r m h)) :
    (y-m/(D:F))*poly 8 r.cs y ≤ r.g*(h:F)+
      r.e*(y-threshold-(y+137/1000-3/10)^2/(2*(3/5))) := by
  apply le_trans (pen_ok r y m h (5*f*f) (-10*f) 5 q)
  apply le_of_eq
  unfold offset
  have fc : f=32047104 := by decide
  rw [fc]
  unfold D;push_cast;ring

theorem point (p : P) (y : F) (a : ℤ) (h : ray p a 1 span=true)
    (hy : (a:F) ≤ (D:F)*y) : 0 ≤ eval ((D:F)*y) p := by
  have q := ray_ok _ _ _ _ _ h (sub_nonneg.mpr hy)
  rwa [Int.cast_one,one_mul,add_sub_cancel] at q

theorem low (r : Record) (y : F) (h : ray (linear (-1) 0 (base r)) L (-1) span = true)
    (hy : y ≤ threshold) : poly 8 r.cs y ≤ 0 := by
  have eq : (L:F) = (D:F)*threshold := by
    rw [show L=281280512 by decide];unfold D threshold;push_cast;ring
  have dx : (D:F)*y ≤ ↑L := by
    rw [eq]
    exact mul_le_mul_of_nonneg_left hy (by unfold D;norm_num)
  have q := ray_ok _ _ _ _ _ h (sub_nonneg.mpr dx)
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg,sub_sub_cancel,
    eval_linear,base_eval] at q
  simp only [Int.cast_zero,Int.cast_neg,Int.cast_one,zero_mul,add_zero,
    neg_one_mul,neg_nonneg] at q
  exact nonpos_of_mul_nonpos_right q (by unfold S D;norm_num)

#print axioms low
#print axioms pen_ok
end Grid
