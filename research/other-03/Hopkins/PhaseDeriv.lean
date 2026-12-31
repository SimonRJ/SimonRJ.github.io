import Hopkins.ScaleLink
import Hopkins.Perturb
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Convergence of all derivatives of the column phases

The column phases are eventually analytic on the open disk. Locally uniform
convergence there can therefore be differentiated any fixed number of times.
This also permits evaluation at points moving inside the disk.
-/

namespace Hopkins

open Filter Topology OPAC038 MeasureTheory

/-- Local uniform convergence of analytic functions is preserved by any
fixed number of complex differentiations. -/
theorem analytic_deriv_limit {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {g : ℂ → ℂ} {U : Set ℂ} (ht : TendstoLocallyUniformlyOn F g l U)
    (ha : ∀ᶠ i in l, AnalyticOnNhd ℂ (F i) U) (hU : IsOpen U) (d : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv d (F i)) (iteratedDeriv d g) l U := by
  induction d with
  | zero => simpa only [iteratedDeriv_zero] using ht
  | succ d ih =>
    have hd : ∀ᶠ i in l, DifferentiableOn ℂ (iteratedDeriv d (F i)) U := by
      filter_upwards [ha] with i hi
      rw [iteratedDeriv_eq_iterate]
      exact (hi.iterated_deriv d).differentiableOn
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv hd hU

variable {s x r : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {γ : ℝ}

/-- Locally uniform convergence on the unit disk for each fixed order. -/
theorem phase_deriv_limit (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ)) (d : ℕ) :
    TendstoLocallyUniformlyOn
      (fun i => iteratedDeriv d (columnPhase (f i) (r i)))
      (iteratedDeriv d (limitPhase x γ)) atTop (Metric.ball (0 : ℂ) 1) :=
  analytic_deriv_limit (phase_limit hf hγ hr) (phase_analytic hf hγ hr).2 Metric.isOpen_ball d

/-- Convergence holds also at a moving point with an interior limit. -/
theorem phase_deriv_at_limit (hf : ProfileLimit s x m f) (hγ : 0 < γ)
    (hr : Tendsto (fun i => r i ^ 2 / s (m i)) atTop (𝓝 γ)) (d : ℕ)
    {u : ℕ → ℂ} {z : ℂ} (hu : Tendsto u atTop (𝓝 z)) (hz : ‖z‖ < 1) :
    Tendsto (fun i => iteratedDeriv d (columnPhase (f i) (r i)) (u i))
      atTop (𝓝 (iteratedDeriv d (limitPhase x γ) z)) := by
  have hm := mem_ball_zero_iff.mpr hz
  refine (phase_deriv_limit hf hγ hr d).tendsto_comp ?_ hm
    (tendsto_nhdsWithin_iff.mpr ⟨hu, hu.eventually (Metric.isOpen_ball.mem_nhds hm)⟩)
  rw [iteratedDeriv_eq_iterate]
  exact ((phase_analytic hf hγ hr).1.iterated_deriv d).continuousOn z hm

/-- Specialization to the actual retained core rank and the original scale. -/
theorem paper_phase_deriv [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch Limit.alpha) x m f) (d : ℕ) :
    TendstoLocallyUniformlyOn
      (fun i => iteratedDeriv d (columnPhase (f i) (paperRank q L j (m i) : ℝ)))
      (iteratedDeriv d (limitPhase x (1 - 1/(j:ℝ)))) atTop (Metric.ball (0 : ℂ) 1) := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hp := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  exact phase_deriv_limit (r := fun i => (paperRank q L j (m i) : ℝ)) hf hp
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop) d

/-- Uniform convergence on every compact subset of the open unit disk. -/
theorem paper_phase_deriv_compact [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) (hm : StrictMono m)
    (hf : ProfileLimit (stretch Limit.alpha) x m f) (d : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    TendstoUniformlyOn
      (fun i => iteratedDeriv d (columnPhase (f i) (paperRank q L j (m i) : ℝ)))
      (iteratedDeriv d (limitPhase x (1 - 1/(j:ℝ)))) atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp
    (paper_phase_deriv q hq L hL j hj hm hf d) K hsub hK

/-- Varying γ near a nonzero parameter preserves local uniform
convergence of the limiting random phase and all its derivatives. -/
theorem phase_perturb_deriv {C : ℝ} (hx : ∀ k : ℕ, ‖x k / k‖ ≤ C)
    {ι : Type*} {l : Filter ι} {g : ι → ℝ} {β : ℝ} (hb : β ≠ 0)
    (hg : Tendsto g l (𝓝 β)) (d : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv d (limitPhase x (g i)))
      (iteratedDeriv d (limitPhase x β)) l (Metric.ball (0 : ℂ) 1) :=
  analytic_deriv_limit (phase_perturb hx hb hg)
    (Eventually.of_forall fun i => limitPhase_analytic hx (g i)) Metric.isOpen_ball d

/-- All derivative orders converge on one probability-one event along
the sequence γⱼ = 1 − 1/j that separates the two ratios. -/
theorem Bounded.ae_phase_perturb_deriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → ℝ} (h : Bounded μ X) :
    ∀ᵐ ω ∂μ, ∀ d : ℕ, TendstoLocallyUniformlyOn
      (fun j : ℕ => iteratedDeriv d (limitPhase (X ω) (1 - 1 / (j : ℝ))))
      (iteratedDeriv d (limitPhase (X ω) 1)) atTop (Metric.ball (0 : ℂ) 1) := by
  filter_upwards [h.ae_phase_analytic, h.ae_phase_perturb] with ω ha hp
  exact analytic_deriv_limit hp (Eventually.of_forall fun _ => ha _) Metric.isOpen_ball

theorem model_ae_phase_perturb_deriv [Palette] :
    ∀ᵐ ω ∂model, ∀ d : ℕ, TendstoLocallyUniformlyOn
      (fun j : ℕ => iteratedDeriv d (limitPhase (exponentialX ω) (1 - 1 / (j : ℝ))))
      (iteratedDeriv d (limitPhase (exponentialX ω) 1)) atTop (Metric.ball (0 : ℂ) 1) :=
  (show Bounded model exponentialX from model_bounded).ae_phase_perturb_deriv

end Hopkins
