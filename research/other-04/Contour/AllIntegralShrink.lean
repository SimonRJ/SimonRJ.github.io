import Contour.AllIntegralNodes

/-! Shrinking cluster and tail budgets uniform in the actual fields. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


theorem shrink_uniform (R : ℝ) (hR : 10^6 ≤ R) {η : ℝ} (hp : 0 < η) (hη : η ≤ 1) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (w : Widths a f R) (U : Fields a R),
      let g := w.geom U
      let D := g.D.contour (rank_eq a)
      ∀ z ∈ g.core,
        ‖Stage.pair D z - (((rank a.row:ℝ)^2:ℝ):ℂ)‖ ≤ η*(rank a.row:ℝ)^2 := by
  obtain ⟨m,H⟩ := widths_uniform (R/η) (hR.trans (le_div_self (by linarith) hp hη))
  obtain ⟨n,G⟩ := gap_depth (show 0 < 1000/η by positivity) 0
  refine ⟨m+n,?_⟩
  intro a hm f hf reg w U g D z hz
  have b := H a (by omega) (Bands.sharp_rank a) f hf reg
  have scale {t : ℝ} (e : t*(R/η) ≤ 1/2000) : t*R ≤ η/2000 := by
    rw [←mul_div_assoc,div_le_iff₀ hp] at e
    linarith only [e]
  have dep (i : Fin a.tail.length) : laterDepth a i ≤ η/1000 := by
    have h := G a (by omega) f i.succ
    rw [pow_zero,mul_one,depth_later,div_mul_eq_mul_div,div_le_iff₀ hp] at h
    linarith only [h]
  have b₀ : η^2/3200 ≤ η := by nlinarith
  exact (w.probeBound U hp hη (scale b.small) (fun i => scale (b.later i).2.2) dep z hz).trans
    (mul_le_mul_of_nonneg_right b₀ (sq_nonneg _))

theorem tail_uniform {η : ℝ} (hp : 0 < η) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 2/(rt a.M)^2 ≤ η := by
  obtain ⟨m,H⟩ := exists_nat_gt (2/η)
  refine ⟨m,?_⟩
  intro a hm
  have lo : 1 ≤ (rt a.M) := by
    exact_mod_cast rt_le (show 1 ≤ a.M by have := big_M a.S;omega)
  have b : 2/η ≤ (rt a.M)^2 :=
    H.le.trans ((rt_le hm).trans (le_self_pow₀ lo (by decide)))
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [(div_le_iff₀ hp).mp b])

theorem rank_le_sqrt (a : Sample) :
    (rank a.row:ℝ)^2 ≤ 2*√((col:ℝ)*a.n) := by
  have rm : (rank a.row:ℝ)^2 ≤ a.M := by rw [sq];exact_mod_cast a.fit.upper
  have e : rt a.M = √((col:ℝ)*a.n) := by rw [← a.S.root,Real.sqrt_sq (rt_nonneg _)]
  rw [← e]
  linarith only [rm,rt_low a.M,rt_nonneg a.M]

end Contour.Torus.Iterated.Fitted.Outside
