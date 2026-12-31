import Contour.AllIntegralErrors

/-! A separate mass bound for every nonempty set of exceptional labels.
The bound applies to any measurable function below the soft majorant. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset UnitAddTorus Real Metric
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {c C : ℝ}

theorem topMiss_measurable (D : Angles a) (I : Finset (Fin (topDim a+1))) :
    MeasurableSet {z : Space a | topMiss D z = I} := by
  classical
  have e : {z : Space a | topMiss D z = I} =
      ⋂ i, {z : Space a | i ∈ topMiss D z ↔ i ∈ I} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Finset.ext_iff]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  have m : MeasurableSet {z : Space a | i ∈ topMiss D z} := by
    simp only [topMiss,mem_filter,mem_univ,true_and]
    refine MeasurableSet.compl (MeasurableSet.inter ?_ ?_)
    · exact measurable_fst D.narrow_open.measurableSet
    · exact measurableSet_lt (((measurable_pi_apply i).comp measurable_fst).dist
        (D.centre_measurable.comp measurable_fst)) measurable_const
  by_cases hi : i ∈ I
  · simpa only [hi,iff_true] using m
  · simpa only [hi,iff_false] using m.compl

theorem suffixMiss_measurable (w : Fin (tail a) → ℝ) (I : Finset (Fin (tail a))) :
    MeasurableSet {z : Space a | suffixMiss w z = I} := by
  classical
  have e : {z : Space a | suffixMiss w z = I} =
      ⋂ i, {z : Space a | i ∈ suffixMiss w z ↔ i ∈ I} := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Finset.ext_iff]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  have m : MeasurableSet {z : Space a | i ∈ suffixMiss w z} := by
    simp only [suffixMiss,mem_filter,mem_univ,true_and]
    exact (measurableSet_lt (((measurable_pi_apply i).comp measurable_snd).dist
      measurable_const) measurable_const).compl
  by_cases hi : i ∈ I
  · simpa only [hi,iff_true] using m
  · simpa only [hi,iff_false] using m.compl

theorem cell_measurable (D : Angles a) (w : Fin (tail a) → ℝ) (J : Deleted a) :
    MeasurableSet (cell D w J) := by
  classical
  have e : cell D w J = ⋃ I : Finset (Fin (topDim a+1)), ⋃ K : Finset (Fin (tail a)),
      ⋃ _ : I.image (topKey a) ∪ K.image (lateKey a) = J,
        {z | topMiss D z = I} ∩ {z | suffixMiss w z = K} := by
    ext z
    simp only [cell,pickedSet,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,exists_prop]
    constructor
    · intro h
      exact ⟨_,_,h,rfl,rfl⟩
    · rintro ⟨I,K,h,rfl,rfl⟩
      exact h
  rw [e]
  exact MeasurableSet.iUnion fun I => MeasurableSet.iUnion fun K => MeasurableSet.iUnion fun _ =>
    (topMiss_measurable D I).inter (suffixMiss_measurable w K)

namespace Geometry
variable (g : Geometry a)

theorem deleted_measurable (J : Deleted a) : MeasurableSet {x : Circles a | g.deleted x = J} :=
  (pack a).measurable (cell_measurable g.D g.radii J)

theorem deleted_empty (x : Circles a) : g.deleted x = ∅ ↔ pack a x ∈ g.core :=
  empty_iff _ _ _

/-- The pointwise charge of a padded function, at the central scale. -/
theorem PaddedBy.charged {g : Geometry a} {G : Circles a → ℝ} {p : Pieces a}
    (h : g.PaddedBy G c) (sl : Slices f g.D C g.L g.t c g.scales p)
    (sm : Small a (chargeConstant C)) (lb : g.Floors) :
    ∀ᵐ x : Circles a, g.deleted x ≠ ∅ →
      G x ≤ charge a (g.deleted x) (g.scale (sliceScale c g.L p)) (g.factors (g.deleted x)) x := by
  filter_upwards [h] with x hx
  intro ne
  have he : pack a x ∈ g.coreᶜ := fun h => ne ((g.deleted_empty x).mpr h)
  have hj : g.deleted x ∈ Labels.choices (NameAt a) := by simp [Labels.choices,ne]
  have r := sl.price_bound g.large sm hj
  have v : exp (-(Iterated.price (a:=a) (g.deleted x))/2) * g.scale c ≤
      g.scale (sliceScale c g.L p) := by
    have sp : 0 < ∏ i, g.scales i := prod_pos fun i _ => g.hs _
    have tp := g.ht
    unfold scale massScale
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left r (by positivity)
  refine (hx he).trans ((mul_le_mul_of_nonneg_left (g.volume_cost lb sl.scale.le x)
    (exp_pos _).le).trans ?_)
  rw [← mul_assoc,← mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (g.reference_nonneg x)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left v (exp_pos _).le)
  rw [← mul_assoc,← exp_add]
  congr 2
  ring

theorem PaddedBy.cell {g : Geometry a} {G T : Circles a → ℝ} {p : Pieces a}
    (h : g.PaddedBy G c) (sl : Slices f g.D C g.L g.t c g.scales p)
    (sm : Small a (chargeConstant C)) (lb : g.Floors)
    (mt : Measurable T) (nn : ∀ x, 0 ≤ T x) (le : ∀ x, T x ≤ G x)
    (J : Deleted a) (hJ : J ≠ ∅) :
    IntegrableOn T {x | g.deleted x = J} ∧
    (∫ x in {x | g.deleted x = J}, T x) ≤
      exp (-Iterated.price (a:=a) J) * g.mass (sliceScale c g.L p) := by
  have hj : J ∈ Labels.choices (NameAt a) := by simp [Labels.choices,hJ]
  let b := g.scale (sliceScale c g.L p)
  have hb : 0 ≤ b := (g.scale_pos (sliceScale_pos p g.L sl.scale)).le
  let V := charge a J b (g.factors J)
  have iv : Integrable V :=
    (Integrable.fintype_prod_dep (fun i => (g.all_certified J i).finite)).const_mul _
  have pv (x) : 0 ≤ V x := mul_nonneg (mul_nonneg (exp_pos _).le hb)
    (prod_nonneg fun i _ => (g.all_certified J i).nn _)
  have ms := g.deleted_measurable J
  have pt : ∀ᵐ x ∂(volume.restrict {x : Circles a | g.deleted x = J}), T x ≤ V x := by
    rw [ae_restrict_iff' ms]
    filter_upwards [h.charged sl sm lb] with x hx
    intro (e : g.deleted x = J)
    subst e
    exact (le x).trans (hx hJ)
  have it : IntegrableOn T {x | g.deleted x = J} := by
    refine Integrable.mono' iv.integrableOn mt.aestronglyMeasurable ?_
    filter_upwards [pt] with x hx
    rwa [Real.norm_of_nonneg (nn x)]
  refine ⟨it,?_⟩
  refine (integral_mono_ae it iv.integrableOn pt).trans ?_
  refine (setIntegral_le_integral iv (Filter.Eventually.of_forall pv)).trans ?_
  exact charge_estimate hj hb (g.all_certified J)

end Geometry
end Contour.Torus.Iterated.Fitted.Outside
