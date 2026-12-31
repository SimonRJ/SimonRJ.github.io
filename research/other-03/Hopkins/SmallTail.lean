import Hopkins.ConcreteCore
import Hopkins.Rectangles

/-!
# Size of the deletion for the two clusters

The eight new parts have degree negligible on the square-root scale of the
partition ratio. The comparison also allows for twice that degree.
-/

namespace Hopkins

open Filter Topology Real OPAC038.AllScale

private theorem scale_div_sqrt [Palette] (j : ℕ) :
    Tendsto (fun n => paperScale j n / √(n:ℝ)) atTop (𝓝 0) := by
  have hg : Tendsto (fun n => √(M (pal*n))) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact ((M_large.comp pal_tendsto).eventually (eventually_ge_atTop (b^2))).mono
      fun _ h => le_sqrt_of_sq_le h
  apply (hg.const_div_atTop (c (1 - 1 / (j:ℝ)) * √(pal:ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have p := pal_real
  have e : M (pal*n) = √(pal:ℝ) * √(n:ℝ) := by
    unfold M; push_cast; exact Real.sqrt_mul p.le _
  have m0 : 0 < M (pal*n) := by rw [e]; positivity
  have r0 := Real.sqrt_pos.mpr m0
  have sq := Real.mul_self_sqrt m0.le
  change _ = c (1 - 1 / (j:ℝ)) * √(M (pal*n)) / √(n:ℝ)
  rw [div_eq_div_iff r0.ne' (Real.sqrt_pos.mpr np).ne',mul_assoc,← e,mul_assoc,sq]

/-- A buffer twice the total tail degree is negligible at scale √n. -/
theorem tail_sqrt_small [Palette] (q L j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => ((2 * paperTailDegree q L j n : ℕ) : ℝ) / √n) atTop (𝓝 0) := by
  let C := 4 * ((q:ℝ) + 1 / (j:ℝ)) + 12 * q
  have hu : Tendsto (fun n => C * (paperScale j n / √n) + (4 * (L:ℝ)) / √n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((scale_div_sqrt j).const_mul C).add (M_large.const_div_atTop (4 * (L:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [(paper_core j hj).1.eventually (eventually_ge_atTop 0)] with n hn
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  unfold paperTailDegree ratioLayout tailDegree
  dsimp only
  refine (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))).trans ?_
  push_cast
  unfold C
  linarith only [Nat.floor_le (by positivity :
    0 ≤ ((q:ℝ) + 1 / (j:ℝ)) * paperScale j n),
    Nat.floor_le (by positivity : 0 ≤ (q:ℝ) * paperScale j n)]

/-- Keeping the singleton reduces the deletion by one box. -/
theorem tail_reduced_grows [Palette] (q L j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => n - (paperTailDegree q L j n - 1)) atTop atTop := by
  have hg := (OPAC038.Limit.shift_growth (tail_sqrt_small q L j hj)).2.2
  exact tendsto_atTop_mono (fun n => by omega) hg

end Hopkins
