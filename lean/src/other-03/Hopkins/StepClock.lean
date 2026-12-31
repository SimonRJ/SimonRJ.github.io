import Hopkins.Contour
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth clock with exact unit speed near the midpoint

Only the ends are modified. On the first half the parameter is multiplied
by a smooth cutoff. Reflection gives the second half. The two formulas
agree with the identity throughout the middle half.
-/
noncomputable section
namespace Hopkins
open Filter Topology Set Real

def stepClock (t : ℝ) : ℝ :=
  t * smoothTransition (4*t) + (1-t) * (1-smoothTransition (4*(1-t)))

theorem stepClock_smooth : ContDiff ℝ 1 stepClock := by
  have hs : ContDiff ℝ 1 smoothTransition := @smoothTransition.contDiff 1
  exact (contDiff_id.mul (hs.comp (contDiff_const.mul contDiff_id))).add
    ((contDiff_const.sub contDiff_id).mul
      (contDiff_const.sub (hs.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))))

theorem stepClock_reflect (t : ℝ) : stepClock (1-t) = 1 - stepClock t := by
  unfold stepClock
  rw [sub_sub_cancel]
  ring

theorem stepClock_left {t : ℝ} (ht : t ≤ 1/2) :
    stepClock t = t * smoothTransition (4*t) := by
  rw [stepClock, smoothTransition.one_of_one_le (show 1 ≤ 4*(1-t) by linarith)]
  ring

theorem stepClock_zero {t : ℝ} (ht : t ≤ 0) : stepClock t = 0 := by
  rw [stepClock_left (by linarith),smoothTransition.zero_of_nonpos (by linarith),mul_zero]

theorem stepClock_one {t : ℝ} (ht : 1 ≤ t) : stepClock t = 1 := by
  have h := stepClock_reflect t
  rw [stepClock_zero (by linarith)] at h
  linarith only [h]

theorem stepClock_left_bounds {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ 1/2) :
    0 ≤ stepClock t ∧ stepClock t ≤ t := by
  rw [stepClock_left ht]
  exact ⟨mul_nonneg h0 (smoothTransition.nonneg _),
    mul_le_of_le_one_right h0 (smoothTransition.le_one _)⟩

theorem stepClock_range (t : ℝ) : stepClock t ∈ Icc (0:ℝ) 1 := by
  rcases le_total t 0 with h|h
  · rw [stepClock_zero h]
    exact ⟨le_rfl,zero_le_one⟩
  rcases le_total 1 t with h1|h1
  · rw [stepClock_one h1]
    exact ⟨zero_le_one,le_rfl⟩
  rcases le_total t (1/2) with ht|ht
  · obtain ⟨lo,hi⟩ := stepClock_left_bounds h ht
    exact ⟨lo,hi.trans h1⟩
  · have hb := stepClock_left_bounds (sub_nonneg.mpr h1) (by linarith)
    rw [stepClock_reflect] at hb
    constructor <;> linarith [hb.1,hb.2]

theorem stepClock_lt_half {t : ℝ} (ht : t < 1/2) : stepClock t < 1/2 := by
  rcases le_total t 0 with h|h
  · rw [stepClock_zero h]
    norm_num
  exact (stepClock_left_bounds h ht.le).2.trans_lt ht

theorem stepClock_gt_half {t : ℝ} (ht : 1/2 < t) : 1/2 < stepClock t := by
  have hh := stepClock_lt_half (show 1-t < 1/2 by linarith)
  rw [stepClock_reflect] at hh
  linarith only [hh]

theorem stepClock_middle {t : ℝ} (ht : t ∈ Icc (1/4:ℝ) (3/4)) : stepClock t = t := by
  rw [stepClock, smoothTransition.one_of_one_le (show 1 ≤ 4*t by linarith [ht.1]),
    smoothTransition.one_of_one_le (show 1 ≤ 4*(1-t) by linarith [ht.2])]
  ring

theorem step_clock : ∃ H : ℝ → ℝ, ContDiff ℝ 1 H ∧ (∀ t, H t ∈ Icc (0:ℝ) 1) ∧
    (∀ t, t ≤ 0 → H t = 0) ∧ (∀ t, 1 ≤ t → H t = 1) ∧
    (∀ t, H t = 1/2 → t = 1/2) ∧ (∀ᶠ t in 𝓝 (1/2:ℝ), H t = t) := by
  refine ⟨stepClock,stepClock_smooth,stepClock_range,fun _ => stepClock_zero,
    fun _ => stepClock_one,?_,?_⟩
  · intro t he
    rcases lt_trichotomy t (1/2) with h|h|h
    · exact ((stepClock_lt_half h).ne he).elim
    · exact h
    · exact ((stepClock_gt_half h).ne' he).elim
  · exact (show ∀ᶠ t in 𝓝 (1/2:ℝ), t ∈ Icc (1/4:ℝ) (3/4) from
      Icc_mem_nhds (by norm_num) (by norm_num)).mono fun _ => stepClock_middle

end Hopkins
