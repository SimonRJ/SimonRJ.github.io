import Contour.QuantSeverePhysical
import Contour.QuantAngularProduct

/-! Embed the exceptional-later labels into the selected angular pairs.
Only the natural order of the fitted blocks and actual physical labels
are used. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Outside.Severe
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Later Clipped
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def depthExp (a : Sample) (k : Index a) :=
  -(2:ℝ)/3 + (k.val:ℝ)/(3*((a.tail.length:ℝ)+1))

theorem depthExp_eq (a : Sample) (f : ℕ → ℕ) (k : Index a)
    (hk : k ≠ first a) :
    (rt a.M)^(depthExp a k) = (fittedSource a f).depth k := by
  change Fin (a.tail.length+1) at k
  induction k using Fin.cases with
  | zero => exact False.elim (hk rfl)
  | succ i =>
    rw [depth_later,laterDepth,Saddle.delta,if_neg (Nat.succ_ne_zero i.val)]
    rfl

theorem earlier_index (i : Fin a.tail.length) {j : ℕ}
    (hj : j < prior (N a) (n a) i.val) :
    (physicalLabel a (idx a j)).1 < i.succ := by
  rcases Later.locate hj with top|⟨k,hk,hl,hu⟩
  · let v : Fin (N a) := ⟨j,top⟩
    rw [show idx a j = _ from left_index v, physicalLabel_left]
    exact Nat.zero_lt_succ _
  · let u : Fin a.tail.length := ⟨k,hk.trans i.isLt⟩
    obtain ⟨v,rfl⟩ := (block_iff u j).mp (mem_Ico.mpr ⟨hl,hu⟩)
    rw [slot_label]
    exact Fin.succ_lt_succ_iff.mpr hk

theorem unscale {u v : ℝ} (h : u*kap ≤ v) : u ≤ cst*v := by
  have g := mul_le_mul_of_nonneg_left h cst_pos.le
  rwa [mul_left_comm,cst_kap,mul_one] at g

end Contour.Torus.Iterated.Fitted.Outside.Severe

