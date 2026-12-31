import Hopkins.Update

/-!
# Increments of the random phase

The increment is measurable even on the exceptional set, where a series
may fail to converge. We detect summability via convergence along the
countable directed set of finite subsets. On the full measure set of
bounded scaled coordinates the phase has its usual series expansion.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Filter Topology

def pointInc [Palette] (z w : ℂ) (ω : ℕ → ℝ) : ℝ :=
  (limitPhase (exponentialX ω) 1 z - limitPhase (exponentialX ω) 1 w).re

def pointWeight (z w : ℂ) (k : ℕ) : ℝ := ((z^k - w^k).re)/(k:ℝ)

theorem measurable_limitPhase_eval [Palette] (z : ℂ) :
    Measurable (fun ω => limitPhase (exponentialX ω) 1 z) := by
  let a (ω : ℕ → ℝ) (k : ℕ) := (limitCoeff (exponentialX ω) 1 k : ℂ) * z ^ k
  let F (s : Finset ℕ) (ω : ℕ → ℝ) := ∑ k ∈ s, a ω k
  let S := {ω | Summable (a ω)}
  have hm (s : Finset ℕ) : Measurable (F s) := by
    apply Finset.measurable_sum
    intro k _
    have hc : Measurable (fun ω => limitCoeff (exponentialX ω) 1 k) := by
      by_cases hk : k = 0
      · simp only [limitCoeff, if_pos hk]
        exact measurable_const
      · simp only [limitCoeff, if_neg hk, div_one]
        exact ((measurable_exponentialX k).sub_const _).div_const _
    exact (Complex.measurable_ofReal.comp hc).mul_const _
  have hs : MeasurableSet S := measurableSet_exists_tendsto (l := atTop) hm
  apply measurable_of_tendsto_metrizable (f := fun n => S.indicator (F (Finset.range n)))
    (fun n => (hm _).indicator hs)
  apply tendsto_pi_nhds.mpr
  intro ω
  by_cases hω : ω ∈ S
  · simp only [Set.indicator_of_mem hω]
    exact (show Summable (a ω) from hω).hasSum.tendsto_sum_nat
  · simp only [Set.indicator_of_not_mem hω]
    change Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 (∑' k, a ω k))
    rw [tsum_eq_zero_of_not_summable hω]
    exact tendsto_const_nhds

theorem measurable_pointInc [Palette] (z w : ℂ) : Measurable (pointInc z w) :=
  Complex.measurable_re.comp ((measurable_limitPhase_eval z).sub (measurable_limitPhase_eval w))

theorem BoundedX.phase_hasSum [Palette] {ω : ℕ → ℝ} (hω : BoundedX ω) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => (limitCoeff (exponentialX ω) 1 k : ℂ) * z ^ k)
      (limitPhase (exponentialX ω) 1 z) := by
  obtain ⟨C,hC⟩ := hω
  apply Summable.hasSum
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left (C + 1)).of_norm_bounded
  intro k
  rw [norm_mul, Complex.norm_real, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hk := hC k
  by_cases h : k = 0
  · rw [limitCoeff, if_pos h, norm_zero]
    exact (norm_nonneg _).trans (hk.trans (le_add_of_nonneg_right zero_le_one))
  rw [limitCoeff, if_neg h, div_one, sub_div]
  refine (norm_sub_le _ _).trans (add_le_add hk ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k:ℝ))]
  exact (div_le_self zero_le_one (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h)))

theorem pointInc_limit [Palette] {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ∀ᵐ ω ∂model, Tendsto (fun n => ∑ k ∈ Finset.range n,
      pointWeight z w k * (exponentialX ω k - 1)) atTop (𝓝 (pointInc z w ω)) := by
  filter_upwards [ae_boundedX] with ω hω
  apply HasSum.tendsto_sum_nat
  apply (Complex.hasSum_re ((hω.phase_hasSum hz).sub (hω.phase_hasSum hw))).congr_fun
  intro k
  by_cases hk : k = 0
  · simp [hk,pointWeight,limitCoeff]
  simp only [pointWeight,limitCoeff,if_neg hk,div_one,← mul_sub,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end Hopkins
