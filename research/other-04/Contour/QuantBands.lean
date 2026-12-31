import Contour.QuantSevereNodes
import Contour.QuantAngularTrace
import Contour.QuantAngularLow
import Contour.QuantFrameHigh
import Contour.QuantDepthPivot

/-! The deletion price counts every label exactly once in the
high and later comparisons. The two bands use the same physical
profile and the same centred displacement. -/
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

open Later
namespace Severe

theorem card_labels (J : Deleted a) (i : Fin a.tail.length) :
    (labels a J i.val).card = removed (a:=a) J i.succ := by
  let h : Fin (a.tail.get i) → ℕ := fun v => laterBefore a i + v.val
  have hin : Function.Injective h := by
    intro v u e
    exact Fin.ext (Nat.add_left_cancel e)
  have he : labels a J i.val = (deletedIn a J i.succ).image h := by
    ext k
    simp only [labels,mem_filter,block_iff,mem_image]
    constructor
    · rintro ⟨⟨v,rfl⟩,e⟩
      rw [slot_label] at e
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨⟨v,rfl⟩,?_⟩
      rw [show h v = laterBefore a i + v.val from rfl,slot_label]
      exact (mem_filter.mp hv).2
  rw [he,card_image_of_injective _ hin,← card_deleted,Fintype.card_subtype]
  rfl

theorem price_split (J : Deleted a) :
    Iterated.price (a:=a) J =
      (removed (a:=a) J (first a):ℝ)*N a + Later.budget (n a) (labels a J) a.tail.length := by
  rw [price_eq,Later.budget,← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin (a.tail.length+1), (a.fittedPlan.ks.get i:ℝ) * removed (a:=a) J i) = _
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [mul_comm]; rfl
  · refine sum_congr rfl (fun i _ => ?_)
    rw [n,dif_pos i.isLt,card_labels,suffix_size]
    rfl

end Severe

namespace PreparedColumn
variable {R : ℝ} (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def bandActual : ℝ :=
  p.highActual U x * (p.softTrace U x * ∏ e ∈ p.selected U x, p.crossFactor U x e)

def bandReference : ℝ :=
  p.highReference U x * ((∏ e ∈ p.selected U x, p.radialFactor U x e) * p.savedTrace U x)

def gain : ℝ := ∑ e ∈ p.selected U x, p.angularGain U x e

theorem band_nonneg (reg : Sweep.Regular (index a.u) a.M f) :
    0 ≤ p.bandReference U x :=
  mul_nonneg (p.highReference_nonneg U x)
    (mul_nonneg (prod_pos (p.radialFactor_pos U x reg)).le (p.savedTrace_pos U x reg).le)

end PreparedColumn

end Contour.Torus.Iterated.Fitted.Outside

