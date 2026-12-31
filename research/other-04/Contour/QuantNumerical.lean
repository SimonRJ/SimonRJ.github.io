import Contour.QuantAverage
import Contour.QuantTopFull
import Contour.QuantKernel
import Contour.QuantLaterIdeal
import Contour.QuantSeriesJet
import Contour.FittedAngles

/-!
# Uniform fitted numerical estimates and the displacement

The threshold depends only on the disk radius. The sample, its regular
profile, both input fields, both indices and both complex arguments come
after this choice. The actual fixed point uses the same fitted laws.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}


theorem numerical_gradient (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ i z, ‖z‖ ≤ 40*R →
          ‖(fittedSource a f).gradient (laws a R) (0 : Index a → Disk R) i z‖ ≤ 1/4 := by
  obtain ⟨m,H⟩ := fitted_gradient_top R hR
  obtain ⟨n,G⟩ := fitted_gradient_later scalar_moments R hR (later_power_jet R hR)
  refine ⟨m+n,?_⟩
  intro b hm bd g hg reg i
  change Fin (b.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact H b (by omega) bd g hg reg
  | succ i => exact G b (by omega) bd g hg reg i

theorem numerical_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f → Numerical a f R := by
  obtain ⟨m,H⟩ := numerical_gradient R hR
  obtain ⟨n,G⟩ := numerical_kernel R hR
  refine ⟨m+n,?_⟩
  intro b hm bd g hg reg
  exact ⟨H b (by omega) bd g hg reg,
    fun u _ hu v _ hv => G b (by omega) bd g hg reg u v hu hv⟩

theorem displacement_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        PreparedColumn a f R ∧ Numerical a f R ∧ Nonempty (Solution a f R) := by
  obtain ⟨m,H⟩ := numerical_uniform R hR
  obtain ⟨n,G⟩ := prepared_uniform R hR
  refine ⟨m+n,?_⟩
  intro b hm bd g hg reg
  have p := G b (by omega) bd g hg reg
  have d := H b (by omega) bd g hg reg
  exact ⟨p,d,p.solve d⟩

end Contour.Torus.Iterated.Fitted.Outside

