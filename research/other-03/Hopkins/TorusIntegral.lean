import Hopkins.LaurentIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Concrete fixed-radius integration of the full character integrand

The product measure gives unit mass to every circle. No asymptotic
hypotheses or conditions on the height gaps enter this identity.
-/
noncomputable section
namespace Hopkins
open MeasureTheory UnitAddTorus OPAC038 OPAC038.FrobeniusPoly
open scoped ComplexConjugate

attribute [local instance] Real.fact_zero_lt_one
local instance circleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev RowTorus (r : ℕ) := UnitAddTorus (Fin (r+1))
def torusMeasure (r : ℕ) : Measure (RowTorus r) := volume

instance (r : ℕ) : IsProbabilityMeasure (torusMeasure r) := by
  unfold torusMeasure
  infer_instance

private theorem fourier_one_ne_zero (x : UnitAddCircle) : fourier 1 x ≠ 0 := by
  rw [fourier_one]
  exact Circle.coe_ne_zero _

theorem fourier_one_pow (x : UnitAddCircle) (a : ℤ) : (fourier 1 x)^a = fourier a x := by
  induction a using Int.induction_on with
  | hz => rw [zpow_zero,fourier_zero]
  | hp n hn => rw [zpow_add₀ (fourier_one_ne_zero x), zpow_one, hn, fourier_add]
  | hn n hn =>
    rw [zpow_sub₀ (fourier_one_ne_zero x), zpow_one, hn, div_eq_iff (fourier_one_ne_zero x),
      ← fourier_add, sub_add_cancel]

variable {r : ℕ}

def torusNodes (ρ : Fin (r+1) → ℂˣ) (x : RowTorus r) (i : Fin (r+1)) : ℂˣ :=
  Units.mk0 ((ρ i : ℂ) * fourier 1 (x i)) (mul_ne_zero (Units.ne_zero _) (fourier_one_ne_zero _))

theorem torus_eval (ρ : Fin (r+1) → ℂˣ) (x : RowTorus r) (u : E r) :
    laurentMon (torusNodes ρ x) u = laurentMon ρ u * mFourier u x := by
  simp only [laurentMon, torusNodes, Units.val_mk0, mul_zpow, fourier_one_pow,
    mFourier, ContinuousMap.coe_mk, Finset.prod_mul_distrib]

theorem torus_moments (ρ : Fin (r+1) → ℂˣ) :
    MonomialMoments (torusMeasure r) (torusNodes ρ) (fun _ => 1) := by
  constructor
  · intro u
    simp only [torus_eval,one_mul,torusMeasure]
    exact (continuous_const.mul (mFourier u).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro u
  have orth := orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin (r+1))) (-u) 0
  simp only [mFourierLp,ContinuousMap.inner_toLp,mFourier_zero,
    ContinuousMap.one_apply,one_mul, mFourier_neg, starRingEnd_self_apply, neg_eq_zero] at orth
  simp only [torus_eval, one_mul, integral_const_mul, torusMeasure]
  rw [orth]
  by_cases hu : u = 0
  · simp [hu,laurentMon]
  · simp [hu]

theorem character_torus (row : List ℕ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    (ρ : Fin (row.length-1+1) → ℂˣ) :
    (∫ x, rowIntegrand row n f (torusNodes ρ x) ∂torusMeasure (row.length-1)) =
      (Character.value n row f : ℂ) := by
  simpa only [one_mul] using character_integral row n hn f (torus_moments ρ)

end Hopkins
