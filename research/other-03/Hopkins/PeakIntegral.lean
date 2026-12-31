import Hopkins.SaddlePrefactor
import Hopkins.PaperLimit
import Hopkins.AverageIntegral

/-!
# Integrals at the two actual saddle paths

A pair of witnesses gives a specified winding-one loop for each cluster.
The core may be integrated on any exact rule. Tail radii may depend on
the core point, and the formula does not divide by a core power sum.
-/
noncomputable section
namespace Hopkins
open MeasureTheory OPAC038 Set
open scoped ComplexConjugate

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}

/-- The path chosen here depends only on the witness parameters. -/
def PeakWitness.curve (h : PeakWitness g q₁ u a) : ℝ → ℂ := Classical.choose h

theorem PeakWitness.curve_spec (h : PeakWitness g q₁ u a) :
    OneTurn h.curve ∧ ContDiffOn ℝ 1 h.curve (Icc 0 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, h.curve (1-t) = conj (h.curve t)) ∧
    ∃ t ∈ Ioo (0:ℝ) 1, h.curve t = a ∧ 0 < a.im ∧ u = a.re / ‖a‖ ∧
      PeakAt h.curve g q₁ t ∧ PeakAt h.curve g q₁ (1-t) ∧
      cost g q₁ (h.curve (1-t)) = cost g q₁ a ∧
      ∀ s ∈ Icc (0:ℝ) 1, s ≠ t → s ≠ 1-t → cost g q₁ (h.curve s) < cost g q₁ a :=
  Classical.choose_spec h

def peakContours (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (i : Fin 8) : ℝ → ℂ := if i.val < 2 then ha.curve else hb.curve

theorem peak_contour_moments (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (ρ : Fin 8 → ℂˣ) :
    MonomialMoments (cubeMeasure 7)
      (fun y i => ρ i * contourNodes (peakContours ha hb) y i)
      (contourJacobian (peakContours ha hb)) := by
  apply rescaled_contour_moments
  · intro i
    unfold peakContours
    split
    · exact ha.curve_spec.1
    · exact hb.curve_spec.1
  · intro i
    unfold peakContours
    split
    · exact ha.curve_spec.2.1
    · exact hb.curve_spec.2.1

def peakIntegral (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ) (ρ : Fin 8 → ℂˣ) : ℂ :=
  ∫ y, contourJacobian (peakContours ha hb) y *
    averageKernel A.H A.first A.second L n f z (fun i => ρ i * contourNodes (peakContours ha hb) y i)
    ∂cubeMeasure 7

theorem peak_extraction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin A.H.length → ℂˣ} {J : Ω → ℂ} (hz : CoreMoments μ Z J)
    (ρ : Ω → Fin 8 → ℂˣ) :
    Integrable (fun x => J x * peakIntegral ha hb A L n f (Z x) (ρ x)) μ ∧
    (∫ x, J x * peakIntegral ha hb A L n f (Z x) (ρ x) ∂μ) = (Character.value n (A.row L) f : ℂ) :=
  (average_extraction_full A.H A.first A.second L n hn f hz
    (fun x => peak_contour_moments ha hb (ρ x))).2

theorem peak_extraction_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin A.H.length → ℂˣ} {J : Ω → ℂ} (hz : CoreMoments μ Z J)
    (ρ : Ω → Fin 8 → ℂˣ) :
    Integrable (fun x => (J x * peakIntegral ha hb A L n f (Z x) (ρ x)).re) μ ∧
    (∫ x, (J x * peakIntegral ha hb A L n f (Z x) (ρ x)).re ∂μ) =
      (Character.value n (A.row L) f : ℝ) :=
  average_extraction_real A.H A.first A.second L n hn f hz
    (fun x => peak_contour_moments ha hb (ρ x))

section CoreChart

open UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

abbrev CoreTorus (d : ℕ) := UnitAddTorus (Fin d)
def coreMeasure (d : ℕ) : Measure (CoreTorus d) := volume

instance (d : ℕ) : IsProbabilityMeasure (coreMeasure d) := by
  unfold coreMeasure
  infer_instance

def coreNodes {d : ℕ} (ρ : Fin d → ℂˣ) (x : CoreTorus d) (i : Fin d) : ℂˣ :=
  Units.mk0 ((ρ i : ℂ) * fourier 1 (x i)) (mul_ne_zero (Units.ne_zero _) (by
    rw [fourier_one]
    exact Circle.coe_ne_zero _))

theorem core_moments {d : ℕ} (ρ : Fin d → ℂˣ) :
    CoreMoments (coreMeasure d) (coreNodes ρ) (fun _ => 1) := by
  cases d with
  | zero =>
    constructor
    · intro u
      simp
    · intro u
      rw [Subsingleton.elim u 0]
      simp
  | succ d => exact (torus_moments ρ).core

end CoreChart

def atLayout [Palette] (q L j n : ℕ) := ratioLayout paperScale paperCore q L j n

/-- A fully specified iterated contour integral for the row used in the
limit theorem. The two paths come from the actual perturbation witnesses. -/
theorem actual_row_integral [Palette] (q L j n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) {x : ℕ → ℝ}
    (ha : PeakWitness (limitPhase x (1 - 1/(j:ℝ))) (q + 1/(j:ℝ)) u a)
    (hb : PeakWitness (limitPhase x (1 - 1/(j:ℝ))) q v b)
    (σ : Fin (atLayout q L j n).H.length → ℂˣ)
    (ρ : CoreTorus (atLayout q L j n).H.length → Fin 8 → ℂˣ) :
    (∫ s, peakIntegral ha hb (atLayout q L j n) L n f (coreNodes σ s) (ρ s)
      ∂coreMeasure (atLayout q L j n).H.length) =
      (Character.value n (actualRow q L j n) f : ℂ) := by
  simpa only [one_mul] using
    (peak_extraction ha hb (atLayout q L j n) L n hn f (core_moments σ) ρ).2

end Hopkins
