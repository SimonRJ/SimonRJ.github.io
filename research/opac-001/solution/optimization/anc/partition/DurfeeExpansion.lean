import DurfeePartial
import DurfeeTail

/-! Explicit versions of the partial fractions at small square sizes. -/
namespace OPAC.Durfee.PF

theorem D1 (m : Nat) (t : Int) : DZ 1 m t =
    Y 1 1 (t-m) := by
  rw [Dall 1 (by decide)]
  simp only [terms,tri,eps,Int.one_mul,Int.zero_add,
    Int.sub_zero,Int.natCast_add,Int.natCast_one,Int.natCast_zero]
  <;> grind

theorem D2 (m : Nat) (t : Int) : DZ 2 m t =
    Y 2 1 (t-m) - Y 2 2 (t-2*m-1) := by
  rw [Dall 2 (by decide)]
  simp only [terms,tri,eps,Int.one_mul,Int.neg_mul,Int.zero_add,Int.add_neg_eq_sub,
    Int.sub_zero,Int.natCast_add,Int.natCast_one,Int.natCast_zero]
  <;> grind

theorem D3 (m : Nat) (t : Int) : DZ 3 m t =
    Y 3 1 (t-m) - Y 3 2 (t-2*m-1) + Y 3 3 (t-3*m-3) := by
  rw [Dall 3 (by decide)]
  simp only [terms,tri,eps,Int.neg_neg,Int.one_mul,Int.neg_mul,Int.zero_add,Int.add_neg_eq_sub,
    Int.sub_zero,Int.natCast_add,Int.natCast_one,Int.natCast_zero]
  <;> grind

theorem D4 (m : Nat) (t : Int) : DZ 4 m t =
    Y 4 1 (t-m) - Y 4 2 (t-2*m-1) + Y 4 3 (t-3*m-3) - Y 4 4 (t-4*m-6) := by
  rw [Dall 4 (by decide)]
  simp only [terms,tri,eps,Int.neg_neg,Int.one_mul,Int.neg_mul,Int.zero_add,Int.add_neg_eq_sub,
    Int.sub_zero,Int.natCast_add,Int.natCast_one,Int.natCast_zero]
  <;> grind

theorem D5 (m : Nat) (t : Int) : DZ 5 m t =
    Y 5 1 (t-m) - Y 5 2 (t-2*m-1) + Y 5 3 (t-3*m-3) - Y 5 4 (t-4*m-6) + Y 5 5 (t-5*m-10) := by
  rw [Dall 5 (by decide)]
  simp only [terms,tri,eps,Int.neg_neg,Int.one_mul,Int.neg_mul,Int.zero_add,Int.add_neg_eq_sub,
    Int.sub_zero,Int.natCast_add,Int.natCast_one,Int.natCast_zero]
  <;> grind

theorem T5 (m : Nat) (t : Int) : clear 5 (TZ 5 m) t =
    g 1 (t-m) - g 2 (t-2*m-1) + g 3 (t-3*m-3) - g 4 (t-4*m-6) + g 5 (t-5*m-10) := by
  rw [Tall 5 (by decide),show W 5=g by rfl]
  simp only [terms,tri,eps,Int.neg_neg,Int.one_mul,Int.neg_mul,Int.zero_add,Int.add_neg_eq_sub,
    Int.sub_zero,Int.natCast_add,Int.natCast_one,Int.natCast_zero]
  <;> grind

#print axioms D5
#print axioms T5
end OPAC.Durfee.PF
