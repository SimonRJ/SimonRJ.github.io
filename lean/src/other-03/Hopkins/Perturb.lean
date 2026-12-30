import Hopkins.PhaseLimit
import Hopkins.Model

/-!
# Changing the phase parameter

The scaled coordinates `x k / k` are almost surely bounded. On this one
event the phases are analytic for every positive parameter and the
harmonic correction formula holds throughout the disk. A uniform bound
on the difference gives local uniform convergence as the parameter varies.
-/

noncomputable section
namespace Hopkins

open Filter Topology MeasureTheory

/-- The correction series ∑ z^k/k for positive indices. -/
def harmonicPhase := phaseSeries (fun k => 1 / (k : ℝ))

private theorem harmonic_bound (k : ℕ) : ‖1 / (k : ℝ)‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  have hk' : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
  simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hk'

private theorem phase_summable {a : ℕ → ℝ} {C : ℝ} (ha : ∀ k, ‖a k‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun k => (a k : ℂ) * z ^ k) := by
  apply ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left C).of_norm_bounded
  intro k
  rw [norm_mul, Complex.norm_real, norm_pow]
  exact mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (norm_nonneg z) k)

private theorem phase_norm_le {a : ℕ → ℝ} {C : ℝ} (ha : ∀ k, ‖a k‖ ≤ C)
    {ρ : ℝ} (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖phaseSeries a z‖ ≤ C * (1 - ρ)⁻¹ := by
  apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one ((norm_nonneg z).trans hz) hρ).mul_left C)
  intro k
  rw [norm_mul, Complex.norm_real, norm_pow]
  exact mul_le_mul (ha k) (pow_le_pow_left₀ (norm_nonneg z) hz k)
    (pow_nonneg (norm_nonneg z) k) ((norm_nonneg _).trans (ha k))

private theorem coeff_split (x : ℕ → ℝ) (γ : ℝ) (k : ℕ) :
    limitCoeff x γ k = γ⁻¹ * (x k / k) - 1 / k := by
  by_cases hk : k = 0
  · simp [hk, limitCoeff]
  rw [limitCoeff, if_neg hk, sub_div, div_eq_mul_inv (x k) γ, mul_comm (x k), mul_div_assoc]

variable {x : ℕ → ℝ} {C : ℝ}

theorem limitPhase_analytic (hx : ∀ k : ℕ, ‖x k / k‖ ≤ C) (γ : ℝ) :
    AnalyticOnNhd ℂ (limitPhase x γ) (Metric.ball (0 : ℂ) 1) := by
  apply phaseSeries_analytic (B := ‖γ⁻¹‖ * C + 1)
  intro k
  rw [coeff_split]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (harmonic_bound k))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _)

private theorem phase_split (hx : ∀ k : ℕ, ‖x k / k‖ ≤ C) (γ : ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    limitPhase x γ z = (↑γ⁻¹ : ℂ) * phaseSeries (fun k => x k / k) z - harmonicPhase z := by
  have h₁ := phase_summable (a := fun k => x k / k) hx hz
  have h₂ := phase_summable (a := fun k => 1 / k) harmonic_bound hz
  unfold limitPhase harmonicPhase phaseSeries
  rw [← h₁.tsum_mul_left, ← (h₁.mul_left _).tsum_sub h₂]
  apply tsum_congr
  intro k
  rw [coeff_split, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc]

/-- Exact parameter change with the harmonic correction made explicit. -/
theorem phase_perturb_identity (hx : ∀ k : ℕ, ‖x k / k‖ ≤ C) (γ : ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    limitPhase x γ z = (↑γ⁻¹ : ℂ) * limitPhase x 1 z + ((↑γ⁻¹ : ℂ) - 1) * harmonicPhase z := by
  rw [phase_split hx γ hz, phase_split hx 1 hz]
  simp only [inv_one, Complex.ofReal_one, one_mul]
  ring

/-- Dependence on the inverse parameter is Lipschitz on every smaller disk. -/
theorem phase_perturb_bound (hx : ∀ k : ℕ, ‖x k / k‖ ≤ C) (β γ : ℝ)
    {ρ : ℝ} (hρ : ρ < 1) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    dist (limitPhase x β z) (limitPhase x γ z) ≤
      ‖β⁻¹ - γ⁻¹‖ * (C * (1 - ρ)⁻¹) := by
  rw [dist_eq_norm, phase_split hx β (hz.trans_lt hρ), phase_split hx γ (hz.trans_lt hρ),
    sub_sub_sub_cancel_right, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (phase_norm_le hx hρ hz) (norm_nonneg _)

theorem phase_perturb_disk (hx : ∀ k : ℕ, ‖x k / k‖ ≤ C)
    {ι : Type*} {l : Filter ι} {g : ι → ℝ} {β : ℝ} (hb : β ≠ 0)
    (hg : Tendsto g l (𝓝 β)) {ρ : ℝ} (hρ : ρ < 1) :
    TendstoUniformlyOn (fun i => limitPhase x (g i)) (limitPhase x β) l
      (Metric.closedBall (0 : ℂ) ρ) := by
  have ht := ((hg.inv₀ hb).const_sub β⁻¹).norm.mul_const (C * (1 - ρ)⁻¹)
  rw [sub_self, norm_zero, zero_mul] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually_lt_const hε] with i hi z hz
  exact lt_of_le_of_lt (phase_perturb_bound hx β (g i) hρ (mem_closedBall_zero_iff.mp hz)) hi

theorem phase_perturb (hx : ∀ k : ℕ, ‖x k / k‖ ≤ C)
    {ι : Type*} {l : Filter ι} {g : ι → ℝ} {β : ℝ} (hb : β ≠ 0)
    (hg : Tendsto g l (𝓝 β)) :
    TendstoLocallyUniformlyOn (fun i => limitPhase x (g i)) (limitPhase x β) l
      (Metric.ball (0 : ℂ) 1) := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  obtain ⟨ρ, hzρ, hρ⟩ := exists_between (mem_ball_zero_iff.mp hz)
  exact ⟨Metric.closedBall (0 : ℂ) ρ, nhdsWithin_le_nhds
    (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hzρ)),
    Metric.tendstoUniformlyOn_iff.mp (phase_perturb_disk hx hb hg hρ) ε hε⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℕ → ℝ}

theorem ExpLaw.ae_phase_bound (h : ExpLaw μ (fun ω k => X ω k / k)) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ k : ℕ, ‖X ω k / k‖ ≤ C := by
  filter_upwards [h.ae_bounded] with ω hω
  obtain ⟨B, hB⟩ := hω
  refine ⟨B, ?_⟩
  intro k
  have hk : 0 ≤ X ω k / k := by
    by_cases hk : k = 0
    · simp [hk]
    · exact h.2.1 ω k (Nat.pos_of_ne_zero hk)
  rw [Real.norm_of_nonneg hk]
  exact hB k

theorem ExpLaw.ae_phase_analytic (h : ExpLaw μ (fun ω k => X ω k / k)) :
    ∀ᵐ ω ∂μ, ∀ γ : ℝ, AnalyticOnNhd ℂ (limitPhase (X ω) γ) (Metric.ball (0 : ℂ) 1) := by
  filter_upwards [h.ae_phase_bound] with ω hω
  obtain ⟨_, hx⟩ := hω
  exact limitPhase_analytic hx

theorem ExpLaw.ae_phase_perturb_disk (h : ExpLaw μ (fun ω k => X ω k / k)) :
    ∀ᵐ ω ∂μ, ∀ ρ < (1 : ℝ), TendstoUniformlyOn (limitPhase (X ω)) (limitPhase (X ω) 1)
      (𝓝 1) (Metric.closedBall (0 : ℂ) ρ) := by
  filter_upwards [h.ae_phase_bound] with ω hω
  obtain ⟨_, hx⟩ := hω
  exact fun _ hρ => phase_perturb_disk hx one_ne_zero tendsto_id hρ

/-- The specific perturbation used to separate the two cluster ratios. -/
theorem ExpLaw.ae_phase_perturb (h : ExpLaw μ (fun ω k => X ω k / k)) :
    ∀ᵐ ω ∂μ, TendstoLocallyUniformlyOn
      (fun j : ℕ => limitPhase (X ω) (1 - 1 / (j : ℝ))) (limitPhase (X ω) 1)
      atTop (Metric.ball (0 : ℂ) 1) := by
  filter_upwards [h.ae_phase_bound] with ω hω
  obtain ⟨_, hx⟩ := hω
  apply phase_perturb hx one_ne_zero
  simpa only [sub_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_sub 1

theorem model_ae_phase_analytic :
    ∀ᵐ ω ∂model, ∀ γ : ℝ,
      AnalyticOnNhd ℂ (limitPhase (exponentialX ω) γ) (Metric.ball (0 : ℂ) 1) :=
  model_law.ae_phase_analytic

theorem model_ae_phase_identity :
    ∀ᵐ ω ∂model, ∀ γ : ℝ, ∀ z : ℂ, ‖z‖ < 1 →
      limitPhase (exponentialX ω) γ z = (↑γ⁻¹ : ℂ) * limitPhase (exponentialX ω) 1 z +
        ((↑γ⁻¹ : ℂ) - 1) * harmonicPhase z := by
  filter_upwards [model_law.ae_phase_bound] with ω hω γ z hz
  obtain ⟨_, hx⟩ := hω
  exact phase_perturb_identity hx γ hz

theorem model_ae_phase_perturb_disk :
    ∀ᵐ ω ∂model, ∀ ρ < (1 : ℝ), TendstoUniformlyOn
      (limitPhase (exponentialX ω)) (limitPhase (exponentialX ω) 1)
      (𝓝 1) (Metric.closedBall (0 : ℂ) ρ) :=
  model_law.ae_phase_perturb_disk

theorem model_ae_phase_perturb :
    ∀ᵐ ω ∂model, TendstoLocallyUniformlyOn
      (fun j : ℕ => limitPhase (exponentialX ω) (1 - 1 / (j : ℝ))) (limitPhase (exponentialX ω) 1)
      atTop (Metric.ball (0 : ℂ) 1) :=
  model_law.ae_phase_perturb

end Hopkins
