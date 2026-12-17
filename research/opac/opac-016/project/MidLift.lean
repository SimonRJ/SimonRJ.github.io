import RowDrop
import MidPL

/-! From the integer-count midpoint theorem to the exact standardized
tail hypothesis used by farDrop. No rounding of normalized laws is used. -/
namespace TailData
open Finset MidPL
set_option maxHeartbeats 900000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def coeff (B : Finset Row) (f : Row → ℕ) (deg : Row → ℤ) (i : ℕ) : ℕ :=
  ∑ x ∈ B, if deg x = i then f x else 0

theorem coeff_upper {B : Finset Row} {f : Row → ℕ} {deg : Row → ℤ} {N : ℕ}
    (upper : ∀ x ∈ B, 0 < f x → deg x < N) (k : ℕ) :
    ∑ i ∈ range N, (if k ≤ i then coeff B f deg i else 0) = MidPL.tail B f deg k := by
  simp only [coeff,ite_sum_zero,MidPL.tail]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  by_cases zero : f x = 0
  · simp [zero]
  have h := upper x hx (Nat.pos_of_ne_zero zero)
  by_cases test : (k:ℤ) ≤ deg x
  · rw [if_pos test,sum_eq_single_of_mem (deg x).toNat (mem_range.mpr (by omega))]
    · rw [if_pos (by omega : k ≤ (deg x).toNat),if_pos (by omega : deg x = (deg x).toNat)]
    intro i _ ne
    simp [show deg x ≠ (i:ℤ) by omega]
  rw [if_neg test]
  apply sum_eq_zero
  intro i _
  split_ifs <;> omega

variable {U : ℕ → F} {N : ℕ} {ρ σ : F}

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem scale_tail {B : Finset Row} {f : Row → ℕ} {deg : Row → ℤ}
    (upper : ∀ x ∈ B, 0 < f x → deg x < N)
    (counted : ∀ i < N, ρ * U i = (coeff B f deg i : F)) (k : ℕ) :
    ρ * TailData.tail U N k = (MidPL.tail B f deg k : F) := by
  rw [← coeff_upper upper,TailData.tail,mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  by_cases t : k ≤ i
  · rw [if_pos t,if_pos t,counted i (mem_range.mp hi)]
  simp [t]

theorem normalize_masses {A B C E : F}
    (positive : 0 < ρ) (hb : 0 ≤ ρ*B) (excluded : E ≤ ρ/2000)
    (bound : (ρ*A)*(ρ*B) ≤ (ρ*C)^2 + E*(ρ*B)) :
    (A-1/2000)*B ≤ C^2 := by
  apply le_of_mul_le_mul_left _ (pow_pos positive 2)
  have h := mul_le_mul_of_nonneg_right excluded hb
  linarith only [bound,h]

theorem midpoint_count {s : Finset ℤ} {n : ℕ} {plan : Plan} {f : Row → ℕ}
    {deg : Row → ℤ} {good : Row → Bool} {E : ℤ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, (x+y)/2 ∈ s ∧ (x+y+1)/2 ∈ s)
    (upper : ∀ x ∈ cube s n, 0 < f x → deg x < N)
    (positive : 0 < ρ)
    (counted : ∀ i < N, ρ * U i = (coeff (cube s n) f deg i : F))
    (budget : (excluded (cube s n) f good : F) ≤ ρ/2000)
    (error : (E:F) ≤ 2*σ/3)
    (hp : ∀ x ∈ cube s n, ∀ y ∈ cube s n, good x = true → 0 < f x → 0 < f y →
      f x*f y ≤ f (rounds plan x y).1 * f (rounds plan x y).2 ∧
      deg x+deg y ≤ 2*deg (rounds plan x y).1+E ∧
      deg x+deg y ≤ 2*deg (rounds plan x y).2+E) :
    Midpoint U N σ := by
  intro a c d h
  have z : 2*(a:ℤ)+E ≤ (d:ℤ)+c := by
    have w : 2*(a:F)+(E:F) ≤ (d:F)+c := by linarith only [h,error]
    exact_mod_cast w
  have cmp := tail_transfer s hs n plan f deg good d c a E z hp
  apply normalize_masses positive _ budget
  · rw [scale_tail upper counted,scale_tail upper counted,scale_tail upper counted]
    exact_mod_cast cmp
  rw [scale_tail upper counted]
  exact Nat.cast_nonneg _

#print axioms coeff_upper
#print axioms midpoint_count
end TailData
