import Hopkins.Transfer
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# The analytic phases on the open unit disk

The coefficient at zero is set to zero in both series. The limiting
coefficient at each positive index is obtained by dividing the coordinate
limit by the rank ratio. A common bound then gives uniform convergence
on each smaller closed disk, including after weighting by powers of the index.
-/

noncomputable section
namespace Hopkins

open Filter Topology

def columnCoeff (f : ℕ → ℕ) (r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (f k : ℝ) / r ^ 2 - 1 / k

def limitCoeff (x : ℕ → ℝ) (γ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (x k / γ - 1) / k

def phaseSeries (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' k : ℕ, (a k : ℂ) * z ^ k

def columnPhase (f : ℕ → ℕ) (r : ℝ) := phaseSeries (columnCoeff f r)

def limitPhase (x : ℕ → ℝ) (γ : ℝ) := phaseSeries (limitCoeff x γ)

variable {s x r : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {γ : ℝ}

private theorem eventual_scale_pos (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ)) :
    ∀ᶠ i in atTop, 0 < s (m i) := by
  filter_upwards [hr.eventually_const_lt hγ] with i hi
  exact lt_of_not_ge fun h => not_le_of_gt hi (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)

theorem phase_coefficient_limit (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ)) (k : ℕ) :
    Tendsto (fun i => columnCoeff (f i) (r i) k) atTop (𝓝 (limitCoeff x γ k)) := by
  by_cases hk : k = 0
  · simp [hk, columnCoeff, limitCoeff, tendsto_const_nhds]
  simp only [columnCoeff, limitCoeff, if_neg hk, sub_div, div_right_comm (x k) γ]
  apply (((hf.1 k (Nat.pos_of_ne_zero hk)).div hr hγ.ne').sub_const (1 / (k : ℝ))).congr'
  filter_upwards [eventual_scale_pos hγ hr] with i hi
  rw [Pi.div_apply, div_div_div_cancel_right₀ hi.ne']

/-- A common bound for all coefficients of sufficiently late columns
and of the limiting phase. -/
theorem phase_coefficient_bound (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ)) :
    ∃ B : ℝ, (∀ k, ‖limitCoeff x γ k‖ ≤ B) ∧
      ∀ᶠ i in atTop, ∀ k, ‖columnCoeff (f i) (r i) k‖ ≤ B := by
  obtain ⟨C, hC⟩ := hf.2
  let B := |C| / (γ / 2) + 1
  have hb : ∀ᶠ i in atTop, ∀ k, ‖columnCoeff (f i) (r i) k‖ ≤ B := by
    filter_upwards [eventual_scale_pos hγ hr, hr.eventually_const_lt (half_lt_self hγ)]
      with i hi hi' k
    by_cases hk : k = 0
    · simp only [columnCoeff, if_pos hk, norm_zero, B]
      positivity
    have hk' : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
    rw [columnCoeff, if_neg hk]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)),
        ← div_div_div_cancel_right₀ hi.ne']
      exact (div_le_div_of_nonneg_right ((hC i k).trans (le_abs_self _))
        ((half_pos hγ).trans hi').le).trans
          (div_le_div_of_nonneg_left (abs_nonneg C) (half_pos hγ) hi'.le)
    · rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
      simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hk'
  exact ⟨B, fun k => le_of_tendsto (phase_coefficient_limit hf hγ hr k).norm
    (hb.mono fun _ h => h k), hb⟩

/-- A bounded scalar coefficient sequence has radius at least one. -/
theorem phaseSeries_analytic {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, ‖a k‖ ≤ B) :
    AnalyticOnNhd ℂ (phaseSeries a) (Metric.ball (0 : ℂ) 1) := by
  let c (k : ℕ) := (a k : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : 1 ≤ p.radius := by
    rw [← ENNReal.coe_one]
    apply p.le_radius_of_bound B
    intro k
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, c, Complex.norm_real,
      NNReal.coe_one, one_pow, mul_one] using ha k
  have ht := ((p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono
    zero_lt_one hrad).analyticOnNhd
  have he : phaseSeries a = p.sum := by
    funext z
    exact (FormalMultilinearSeries.ofScalars_sum_eq c z).symm
  rwa [he, ← Metric.emetric_ball, ENNReal.ofReal_one]

/-- For an actual partition, finite support gives analyticity at each degree
without taking a limit or requiring a lower bound on the rank. -/
theorem columnPhase_analytic {n : ℕ} {g : ℕ → ℕ} (hg : OPAC038.Profile n g) (R : ℝ) :
    AnalyticOnNhd ℂ (columnPhase g R) (Metric.ball (0 : ℂ) 1) := by
  apply phaseSeries_analytic (B := (n : ℝ) / R ^ 2 + 1)
  intro k
  by_cases hk : k = 0
  · simp only [columnCoeff, if_pos hk, norm_zero]
    positivity
  have hk' : 1 ≤ k := Nat.pos_of_ne_zero hk
  have hb : g k ≤ n := by
    by_cases h : n < k
    · rw [hg.2.1 k h]
      exact Nat.zero_le _
    have ht : k * g k ≤ OPAC038.weight n g :=
      OPAC038.total_ge n (fun i => i * g i) k hk' (le_of_not_gt h)
    exact (Nat.le_mul_of_pos_left (g k) hk').trans (ht.trans_eq hg.2.2)
  rw [columnCoeff, if_neg hk]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg R)
  · rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one
      (Nat.one_le_cast.mpr hk' : 1 ≤ (k : ℝ))

theorem phase_analytic (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ)) :
    AnalyticOnNhd ℂ (limitPhase x γ) (Metric.ball (0 : ℂ) 1) ∧
      ∀ᶠ i in atTop, AnalyticOnNhd ℂ (columnPhase (f i) (r i)) (Metric.ball (0 : ℂ) 1) := by
  obtain ⟨_, hb, hb'⟩ := phase_coefficient_bound hf hγ hr
  exact ⟨phaseSeries_analytic hb, hb'.mono fun _ h => phaseSeries_analytic h⟩

/-- Tannery's theorem applied to the majorant of the difference series.
The kernel may include powers of the index or differentiated monomials. -/
theorem phase_kernel_limit (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ))
    {D : Set ℂ} (K : ℕ → ℂ → ℂ) {b : ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ k, 0 ≤ b k) (hK : ∀ k z, z ∈ D → ‖K k z‖ ≤ b k) :
    TendstoUniformlyOn
      (fun i z => ∑' k, (columnCoeff (f i) (r i) k : ℂ) * K k z)
      (fun z => ∑' k, (limitCoeff x γ k : ℂ) * K k z) atTop D := by
  obtain ⟨B, hx, hf'⟩ := phase_coefficient_bound hf hγ hr
  let E (i k : ℕ) := ‖limitCoeff x γ k - columnCoeff (f i) (r i) k‖ * b k
  have he (k : ℕ) : Tendsto (fun i => E i k) atTop (𝓝 0) := by
    simpa only [E, sub_self, norm_zero, zero_mul] using
      ((phase_coefficient_limit hf hγ hr k).const_sub (limitCoeff x γ k)).norm.mul_const (b k)
  have hbound : ∀ᶠ i in atTop, ∀ k, ‖E i k‖ ≤ (B + B) * b k := by
    filter_upwards [hf'] with i hi k
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hb0 k) : 0 ≤ E i k)]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hx k) (hi k))) (hb0 k)
  have ht := tendsto_tsum_of_dominated_convergence (f := E) (g := fun _ => 0)
    (hb.mul_left (B + B)) he hbound
  rw [tsum_zero] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε, hbound, hf'] with i hi hb' hi' z hz
  have hs (a : ℕ → ℝ) (ha : ∀ k, ‖a k‖ ≤ B) :
      Summable (fun k => (a k : ℂ) * K k z) := by
    apply (hb.mul_left B).of_norm_bounded
    intro k
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (ha k) (hK k z hz) (norm_nonneg _) ((norm_nonneg _).trans (ha k))
  rw [dist_eq_norm, ← (hs _ hx).tsum_sub (hs _ hi')]
  refine lt_of_le_of_lt (tsum_of_norm_bounded
    (((hb.mul_left (B + B)).of_norm_bounded _ hb').hasSum) ?_) hi
  intro k
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hK k z hz) (norm_nonneg _)

/-- Uniform convergence after multiplying each coefficient of index `k`
by `k ^ d`, for any fixed nonnegative integer `d`. -/
theorem phase_moment_limit_disk (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (d : ℕ) :
    TendstoUniformlyOn
      (fun i z => ∑' k, (columnCoeff (f i) (r i) k : ℂ) * ((k : ℂ) ^ d * z ^ k))
      (fun z => ∑' k, (limitCoeff x γ k : ℂ) * ((k : ℂ) ^ d * z ^ k))
      atTop (Metric.closedBall (0 : ℂ) ρ) := by
  have hb := summable_pow_mul_geometric_of_norm_lt_one d
    (show ‖ρ‖ < 1 by rwa [Real.norm_of_nonneg hρ])
  apply phase_kernel_limit hf hγ hr (fun k z => (k : ℂ) ^ d * z ^ k) hb (by intros; positivity)
  intro k z hz
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (mem_closedBall_zero_iff.mp hz) k) (by positivity)

theorem phase_limit_disk (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    TendstoUniformlyOn (fun i => columnPhase (f i) (r i)) (limitPhase x γ)
      atTop (Metric.closedBall (0 : ℂ) ρ) := by
  simpa only [pow_zero, one_mul, columnPhase, limitPhase, phaseSeries] using
    phase_moment_limit_disk hf hγ hr hρ hρ1 0

theorem phase_limit (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ)) :
    TendstoLocallyUniformlyOn (fun i => columnPhase (f i) (r i)) (limitPhase x γ)
      atTop (Metric.ball (0 : ℂ) 1) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  obtain ⟨ρ, hzρ, hρ⟩ := exists_between (mem_ball_zero_iff.mp hz)
  exact ⟨Metric.closedBall (0 : ℂ) ρ, nhdsWithin_le_nhds
    (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hzρ)),
    Metric.tendstoUniformlyOn_iff.mp
      (phase_limit_disk hf hγ hr ((norm_nonneg z).trans hzρ.le) hρ) ε hε⟩

end Hopkins
