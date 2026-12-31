import Contour.WeylPayment

/-!
The integer cutoff, the continuous range of gaps and the reciprocal frequency band.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
variable [Setup]

namespace Sweep
open Arc Comparison
variable {d u n M r K s : ℕ} {f : ℕ → ℕ} {t b : ℝ}

def gaps (d : ℕ) (t : ℝ) : Prop :=
  2 ≤ (2:ℝ)^(lowerExp d)*t ∧ (2:ℝ)^(2*d)*t ≤ 1

theorem gap_size (hd : 64 ≤ d) (g : gaps d t) : 0 < t ∧ t ≤ 1/1000 := by
  have pos := pos_of_mul_pos_right ((by norm_num : (0:ℝ)<2).trans_le g.1)
    (by positivity : 0 ≤ (2:ℝ)^(lowerExp d))
  have a := (mul_le_mul_of_nonneg_right (pow_mono 10 (2*d) (by omega)) pos.le).trans g.2
  exact ⟨pos,by linarith only [a]⟩

end Sweep

namespace Sweep
variable {d n M K : ℕ} {t : ℝ}

theorem size_bracket (S : Sampling d n M) :
    2^(8*d-3) ≤ M ∧ M ≤ 2^(8*d+2+d/100) := by
  have v := S.scaleLower
  have w := S.scaleUpper
  have hd := S.big
  have l := scale_low d
  have u := scale_high d
  have a : 2^(8*d) = 2^(8*d-3)*2^3 := by
    rw [← pow_add,Nat.sub_add_cancel (by omega : 3 ≤ 8*d)]
  have b : 2^(8*d+2+d/100) = 2^(8*d+d/100)*2^2 := by
    rw [← pow_add,show 8*d+d/100+2 = 8*d+2+d/100 by omega]
  constructor <;> omega

def cutoff_range (M K : ℕ) : Prop := M^4 ≤ K^5 ∧ K^10 ≤ M^9
def gap_range (M : ℕ) (t : ℝ) : Prop :=
  0 < t ∧ 1 ≤ 8*t^3*(rt M)^2 ∧ t^3*rt M ≤ 8

theorem cutoffs (S : Sampling d n M) (c : cutoff_range M K) :
    reach d ≤ K ∧ 1000*K ≤ scale d ∧ 1000*(col*K) ≤ scale d := by
  suffices h : reach d ≤ K ∧ 1000*(col*K) ≤ scale d from
    ⟨h.1,(Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ col_pos)).trans h.2,h.2⟩
  obtain ⟨a,b⟩ := size_bracket S
  have hd := S.big
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le K)
    refine le_trans ?_ ((Nat.pow_le_pow_left a 4).trans c.1)
    unfold reach
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (Nat.zero_le _)
    rw [mul_pow,mul_pow]
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 1000 ≤ 2^10) 10)
      (Nat.mul_le_mul (Nat.pow_le_pow_left S.col_le 10)
        (c.2.trans (Nat.pow_le_pow_left b 9)))) ?_
    refine le_trans ?_ (Nat.pow_le_pow_left (scale_low d) 10)
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem radial (S : Sampling d n M) (c : gap_range M t) : gaps d t := by
  obtain ⟨a,b⟩ := size_bracket S
  have hd := S.big
  obtain ⟨p,lo,hi⟩ := c
  have big : 0 < M := lt_of_lt_of_le (by positivity) a
  have u : rt M ≤ (2:ℝ)^(8*d+3+d/100) := by
    have e : (M:ℝ) ≤ (2:ℝ)^(8*d+2+d/100) := by exact_mod_cast b
    rw [show 8*d+3+d/100 = 8*d+2+d/100+1 by omega,pow_succ]
    linarith only [e,rt_two big]
  have l : (2:ℝ)^(8*d-3) ≤ rt M := by
    exact (show (2:ℝ)^(8*d-3) ≤ (M:ℝ) by exact_mod_cast a).trans (rt_low M)
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow]
    have e : 2^6*(rt M)^2 ≤ ((2:ℝ)^(lowerExp d))^3 := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (rt_nonneg M) u 2) (by positivity : (0:ℝ) ≤ 2^6))
      rw [← pow_mul,← pow_add,← pow_mul]
      exact pow_mono _ _ (by unfold lowerExp;omega)
    linarith only [lo,mul_le_mul_of_nonneg_right e (pow_nonneg p.le 3)]
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,one_pow]
    have e : 2^3*((2:ℝ)^(2*d))^3 ≤ rt M := by
      rw [← pow_mul,← pow_add]
      exact (pow_mono _ _ (by omega)).trans l
    linarith only [hi,mul_le_mul_of_nonneg_right e (pow_nonneg p.le 3)]

end Sweep

namespace Sweep
variable {d n M : ℕ} {t x : ℝ}
def standard (M : ℕ) := ⌊(rt M) ^ ((17:ℝ)/20)⌋₊

theorem big_M (S : Sampling d n M) : 2^24 ≤ M := by
  have hd := S.big
  exact (Nat.pow_le_pow_right (by decide) (by omega : 24 ≤ 8*d-3)).trans (size_bracket S).1

theorem standard_range (h : 2^24 ≤ M) : cutoff_range M (standard M) := by
  let y := (rt M)^((17:ℝ)/20)
  have pos : 0 < M := by omega
  have rp := rt_pos pos
  have one : (1:ℝ) ≤ rt M := by exact_mod_cast rt_le (show 1 ≤ M by omega)
  have a : y^20 = (rt M)^17 := by
    unfold y
    rw [← rpow_mul_natCast rp.le,
      show (17:ℝ)/20 * (↑(20:ℕ)) = (↑(17:ℕ):ℝ) by norm_num,rpow_natCast]
  have v : (standard M:ℝ) ≤ y := Nat.floor_le (by positivity)
  have w : y < (standard M:ℝ)+1 := Nat.lt_floor_add_one y
  have z : 1 ≤ y := one_le_rpow one (by norm_num)
  have b : 1 ≤ (standard M:ℝ) := by
    have j : 0 < standard M := Nat.floor_pos.mpr z
    exact_mod_cast j
  have hi := (pow_le_pow_left₀ (Nat.cast_nonneg _) v 20).trans a.le
  have hi1 := hi.trans (pow_le_pow_left₀ rp.le (rt_two pos) 17)
  have lo := a.ge.trans (pow_le_pow_left₀ (by unfold y;positivity)
    (by linarith only [w,b] : y ≤ 2*(standard M:ℝ)) 20)
  have lo1 := (pow_le_pow_left₀ (Nat.cast_nonneg _) (rt_low M) 17).trans lo
  have lo' : M^17 ≤ (2*standard M)^20 := by exact_mod_cast lo1
  have hi' : standard M ^20 ≤ (2*M)^17 := by exact_mod_cast hi1
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,← pow_mul]
    apply le_of_mul_le_mul_left _ (by decide : 0 < 2^20)
    rw [mul_pow] at lo'
    exact (Nat.mul_le_mul_right _ (show 2^20 ≤ M by omega)).trans
      ((pow_succ' M 16).ge.trans lo')
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,← pow_mul]
    refine hi'.trans ?_
    rw [mul_pow,show 9*2 = 1+17 by decide,pow_add,pow_one]
    exact Nat.mul_le_mul_right _ (by omega)

end Sweep

namespace Sweep
variable {d u K : ℕ} {t : ℝ}

end Sweep

end Contour.Tilt
