import MomentRows
import CellMixture

/-! Interface between the product bounds and the one-variable certificate. -/
namespace TailData
open Finset TailDrop
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem ref_eq {j : ℕ} (hj : j ≤ 8) : (ref j : F) = RawMoments.reference j := by
  interval_cases j <;> norm_num [ref,refNum,RawMoments.reference]

theorem eps_eq {j : ℕ} (hj : j ≤ 8) : (eps j : F) = RawMoments.tolerance j := by
  interval_cases j <;> norm_num [eps,epsNum,RawMoments.tolerance]

theorem smoothErrors {U X x : ℕ → F} {N : ℕ} {σ : F}
    (h : RawMoments.Standard (RawMoments.moment (range N) U X)) (hs : 38 ≤ σ)
    (left : ∀ i, x i = X i - 1/(2*σ)) (right : ∀ i, x (i+1) = X i + 1/(2*σ)) :
    ∀ j ≤ 8, |smooth U x N j - ref j| ≤ eps j := by
  intro j hj
  have e : smooth U x N j = RawMoments.cells (range N) U X (1/(2*σ)) j := by
    unfold smooth avg RawMoments.cells
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [right,left]
  rw [e,ref_eq hj,eps_eq hj]
  exact RawMoments.cellErrors h hs j hj

#print axioms smoothErrors
end TailData
