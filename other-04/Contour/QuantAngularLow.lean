import Contour.QuantAngularTrace

/-! The low-band product cancels the full cost of the selected physical
cross pairs, with both orientations and no loss in the complementary sum. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)


/-- The low product with every trace replaced by its majorant. -/
def softTrace :=
  Bands.softPart (p.physicalRadius U x) (p.physicalAngle U x) f (p.savedSums U x) (standard a.M)

theorem softTrace_nonneg : 0 ≤ p.softTrace U x := Bands.softPart_nonneg

theorem trace_le_soft (reg : Sweep.Regular (index a.u) a.M f) :
    Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x) f (standard a.M) ≤
      p.softTrace U x := by
  apply Bands.trace_le_soft
  intro i _
  by_cases hi : i+1 ∈ powers a f
  · exact .inr (norm_pos_iff.mpr (physical_trace_ne ⟨i+1,hi⟩ U _
      ((p.safe.widths.geom U).saved_bound x) (p.cost _)))
  · rw [powers_iff reg] at hi
    exact .inl (by omega)

theorem low_relative (reg : Sweep.Regular (index a.u) a.M f) :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    let S := p.savedSums U x
    let K := standard a.M
    (p.softTrace U x / p.savedTrace U x)^2 ≤
      exp (Pairs.base ρ y f S K - ∑ e, Pairs.total ρ y f S K e) := by
  intro ρ y S K
  apply le_of_eq
  calc
    _ = ∏ i ∈ range K, exp (Pairs.radialCost ρ y f S (i+1) - ∑ e, Pairs.entry ρ y f S (i+1) e) := by
      unfold softTrace Bands.softPart savedTrace
      rw [← prod_div_distrib,← prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i+1 ∈ powers a f
      · have pos : 0 < ‖S (i+1)‖ := norm_pos_iff.mpr (physical_trace_ne ⟨i+1,hi⟩ U _
          ((p.safe.widths.geom U).saved_bound x) (p.cost _))
        rw [Pairs.sum_entry ρ y f S a.rank_pos (i+1)]
        change (Bands.softPower ‖Torus.S ρ (i+1:ℕ) y‖ ‖S (i+1)‖ (Sweep.cycles f (i+1)) /
          ‖S (i+1)‖^Sweep.cycles f (i+1))^2 = _
        rw [Bands.softPower,mul_div_cancel_left₀ _ (pow_pos pos _).ne',← exp_nat_mul]
        congr 1
        change _ = (Sweep.cycles f (i+1):ℝ)*(‖Torus.S ρ (i+1:ℕ) y‖^2-‖S (i+1)‖^2)/‖S (i+1)‖^2
        push_cast
        field_simp
        ring
      · have hz : Sweep.cycles f (i+1) = 0 := by
          rw [powers_iff reg] at hi
          omega
        simp [Pairs.radialCost,Pairs.entry,term,hz,Bands.softPower]
    _ = _ := by
      rw [← exp_sum,Finset.sum_sub_distrib,Finset.sum_comm (s:=range K)]
      rfl

def residualCost :=
  let ρ := p.physicalRadius U x
  let y := p.physicalAngle U x
  let S := p.savedSums U x
  let K := standard a.M
  Pairs.base ρ y f S K -
    ∑ e ∈ (Pairs.both (p.selected U x))ᶜ, Pairs.total ρ y f S K e

end PreparedColumn
end Contour.Torus.Iterated.Fitted.Outside
