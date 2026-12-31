import Hopkins.ConcreteCore
import Hopkins.Certificates
import Hopkins.PhaseLimit

/-!
# Relating the retained rank to the normalization of the columns

The core length here is measured after both floors, the exact degree
adjustment and deletion of the singleton. Column multiplicities are still
normalized using the original degree.
-/

namespace Hopkins

open Filter Topology Real OPAC038

/-- Actual number of parts in the core, excluding both added clusters. -/
noncomputable def paperRank [Palette] (q L j n : ℕ) : ℕ :=
  (ratioLayout paperScale paperCore q L j n).H.length

theorem paper_layout_rank_grows [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) : Tendsto (paperRank q L j) atTop atTop := by
  have h := (paper_core j hj).1
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply ((paper_layout_rank q hq L hL j hj).pos_mul_atTop zero_lt_one h).congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn.ne'

private theorem layout_gamma_pos {j : ℕ} (hj : 2 ≤ j) : 0 < 1 - 1 / (j:ℝ) := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')

/-- The actual squared rank divided by √n/α tends to the prescribed γ. -/
theorem paper_layout_scale [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => (paperRank q L j n : ℝ)^2 / stretch Limit.alpha n)
      atTop (𝓝 (1 - 1/(j:ℝ))) := by
  have hp := layout_gamma_pos hj
  have ht := ((paper_layout_rank q hq L hL j hj).pow 2).mul_const (1 - 1/(j:ℝ))
  rw [one_pow, one_mul] at ht
  apply ht.congr
  intro n
  have he : paperScale j n ^ 2 = (1 - 1/(j:ℝ)) * stretch Limit.alpha n := by
    rw [paper_scale_eq, Real.sq_sqrt (mul_nonneg hp.le
      (div_nonneg (Real.sqrt_nonneg _) Limit.alpha_pos.le))]
    rfl
  rw [div_pow, he, mul_comm (1 - 1/(j:ℝ)), ← div_div, div_mul_cancel₀ _ hp.ne']
  rfl

private theorem floor_over_rank {r s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hr : Tendsto (fun n => r n / s n) atTop (𝓝 1)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (⌊a * s n⌋₊ : ℝ) / r n) atTop (𝓝 a) := by
  have ht := (tendsto_nat_floor_div_atTop.comp (hs.const_mul_atTop ha)).mul_const a
  rw [one_mul] at ht
  have hh := ht.div hr one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Function.comp_def, Pi.div_apply]
  rw [mul_comm a (s n), ← div_div, div_mul_cancel₀ _ ha.ne', div_div_div_cancel_right₀ hn.ne']

/-- With the actual rank in the denominator, the two floor choices give
the separated ratios prescribed for the two clusters. -/
theorem paper_layout_ratios [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => ((ratioLayout paperScale paperCore q L j n).first : ℝ) /
      paperRank q L j n) atTop (𝓝 ((q:ℝ) + 1/(j:ℝ))) ∧
    Tendsto (fun n => ((ratioLayout paperScale paperCore q L j n).second : ℝ) /
      paperRank q L j n) atTop (𝓝 (q:ℝ)) := by
  have hu := (paper_core j hj).1
  have hr := paper_layout_rank q hq L hL j hj
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  exact ⟨floor_over_rank hu hr (by positivity), floor_over_rank hu hr hp⟩

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

/-- Along a degree subsequence satisfying the profile limit, the actual
core ranks give the manuscript phase locally uniformly on the unit disk. -/
theorem paper_phase_limit [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch Limit.alpha) x m f) :
    TendstoLocallyUniformlyOn
      (fun i => columnPhase (f i) (paperRank q L j (m i) : ℝ))
      (limitPhase x (1 - 1/(j:ℝ))) atTop (Metric.ball (0 : ℂ) 1) := by
  have hp := layout_gamma_pos hj
  exact phase_limit (r := fun i => (paperRank q L j (m i) : ℝ)) hf hp
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop)

/-- Uniform version on each closed disk of radius strictly below one. -/
theorem paper_phase_limit_disk [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch Limit.alpha) x m f) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    TendstoUniformlyOn
      (fun i => columnPhase (f i) (paperRank q L j (m i) : ℝ))
      (limitPhase x (1 - 1/(j:ℝ))) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  have hp := layout_gamma_pos hj
  exact phase_limit_disk (r := fun i => (paperRank q L j (m i) : ℝ)) hf hp
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop) hρ hρ1

end Hopkins
