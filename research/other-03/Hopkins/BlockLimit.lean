import Hopkins.RandomBlock
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# A continuous extension from a summable bound on geometric blocks

The value of the extension on the circle is defined by blocks. Ordinary
power series convergence on the open disk identifies the same function
there, without a claim about absolute convergence on the boundary.
-/
noncomputable section
namespace Hopkins
open Filter Topology Metric MeasureTheory

def boundarySeries [Palette] (ω : ℕ → ℝ) (z : ℂ) := ∑' j : ℕ, randomBlock ω (2^j) z

def BlockControl [Palette] (ω : ℕ → ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖randomBlock ω (2^j) z‖ ≤ 2 / (2:ℝ)^j

theorem block_uniform [Palette] {ω : ℕ → ℝ} (h : BlockControl ω) :
    TendstoUniformlyOn (fun N z => ∑ j ∈ Finset.range N, randomBlock ω (2^j) z)
      (boundarySeries ω) atTop (closedBall (0:ℂ) 1) := by
  have hs : Summable (fun j : ℕ => 2 / (2:ℝ)^j) := by
    simpa only [one_div,div_eq_mul_inv,one_mul,inv_pow] using summable_geometric_two.mul_left 2
  exact tendstoUniformlyOn_tsum_nat_eventually (f := fun j => randomBlock ω (2^j)) hs h

theorem boundary_continuous [Palette] {ω : ℕ → ℝ} (h : BlockControl ω) :
    ContinuousOn (boundarySeries ω) (closedBall 0 1) := by
  apply (block_uniform h).continuousOn
  filter_upwards with N
  apply Continuous.continuousOn
  unfold randomBlock
  exact continuous_finset_sum _ fun _ _ =>
    continuous_finset_sum _ fun _ _ => continuous_const.mul (continuous_id.pow _)

theorem partial_blocks [Palette] (ω : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    (∑ j ∈ Finset.range N, randomBlock ω (2^j) z) =
    ∑ k ∈ Finset.range ((2^N)^4), (limitCoeff (exponentialX ω) 1 k : ℂ) * z^k := by
  induction N with
  | zero => simp [limitCoeff]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,randomBlock,Finset.sum_Ico_eq_sub _ (by gcongr; omega),
      add_sub_cancel, pow_succ' 2 N]

theorem boundary_inside [Palette] {ω : ℕ → ℝ} (hω : BoundedX ω) (hb : BlockControl ω)
    {z : ℂ} (hz : ‖z‖ < 1) : boundarySeries ω z = limitPhase (exponentialX ω) 1 z := by
  have hu := (block_uniform hb).tendsto_at
    (show z ∈ closedBall (0:ℂ) 1 from mem_closedBall_zero_iff.mpr hz.le)
  obtain ⟨C,hC⟩ := hω
  have hs : Summable (fun k : ℕ => (limitCoeff (exponentialX ω) 1 k : ℂ) * z^k) := by
    apply ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left (|C| + 1)).of_norm_bounded
    intro k
    rw [norm_mul,Complex.norm_real,norm_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) k)
    by_cases hk : k = 0
    · simp [limitCoeff,hk]; positivity
    rw [limitCoeff,if_neg hk,div_one,sub_div]
    apply (norm_sub_le _ _).trans
    apply add_le_add ((hC k).trans (le_abs_self C))
    have hp := Nat.one_le_cast (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hk)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le zero_lt_one hp).trans (by simp)
  have ht : Tendsto (fun N : ℕ => (2^N:ℕ)^4) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 4 ≠ 0) _)
      (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  simp only [partial_blocks] at hu
  exact tendsto_nhds_unique hu (hs.hasSum.tendsto_sum_nat.comp ht)

theorem block_exp_bound {m : ℝ} (hm : 1 ≤ m) :
    m^10 * (4 * Real.exp (-(m^2/256))) ≤
      (4 * (256:ℝ)^6 * Nat.factorial 6) / m := by
  have hp := zero_lt_one.trans_le hm
  rw [Real.exp_neg]
  have he := Real.pow_div_factorial_le_exp (m^2/256) (by positivity) 6
  calc
    _ ≤ m^10 * (4 * (((m^2/256)^6 / (Nat.factorial 6:ℝ))⁻¹)) := by
      gcongr
    _ = 4 * (256:ℝ)^6 * Nat.factorial 6 / m^2 := by
      field_simp
      ring
    _ ≤ _ := by gcongr; exact le_self_pow₀ hm (by decide)

end Hopkins
