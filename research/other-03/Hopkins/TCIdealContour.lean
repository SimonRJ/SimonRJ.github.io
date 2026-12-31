import Hopkins.TCTail
import Hopkins.TCUniformContour

/-!
# Regularity of the ideal tail on the eight-dimensional cube

The principal logarithms are continuous since all arguments have positive
real part. The remaining factors are finite Laurent sums or exponentials.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set MeasureTheory Finset

theorem tc_cube_ae : ∀ᵐ x ∂cubeMeasure 7, x ∈ Icc (0:Fin 8 → ℝ) 1 := by
  have hp : Tendsto id (ae (cubeMeasure 7))
      (Filter.pi (fun _ : Fin 8 => ae unitInterval)) :=
    tendsto_id.mono_right Measure.ae_pi_le_pi
  have h : ∀ᵐ x ∂cubeMeasure 7, ∀ i, x i ∈ Ioc (0:ℝ) 1 :=
    ae_all_iff.mpr fun i => (tendsto_pi.mp hp i).eventually
      (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h] with x hx
  exact ⟨fun i => (hx i).1.le,fun i => (hx i).2⟩

variable {C : Fin 8 → ℝ → ℂ} {f : ℕ → ℕ} {n : ℕ}

theorem tc_contour_continuous (ht : ∀ i, OneTurn (C i)) (i : Fin 8) :
    ContinuousOn (fun x => (contourNodes C x i:ℂ)) (Icc (0:Fin 8 → ℝ) 1) := by
  have h := (ht i).cont.comp
    ((continuous_apply i : Continuous (fun x : Fin 8 → ℝ => x i)).continuousOn
      (s := Icc (0:Fin 8 → ℝ) 1)) (fun _ hx => ⟨hx.1 i,hx.2 i⟩)
  exact h.congr (fun _ hx => (ht i).unit_eq ⟨hx.1 i,hx.2 i⟩)

theorem tc_tailAverage_continuous (ht : ∀ i, OneTurn (C i)) (t₁ t₂ L : ℕ) :
    ContinuousOn (fun x => tailAverage t₁ t₂ L (contourNodes C x)) (Icc (0:Fin 8 → ℝ) 1) := by
  unfold tailAverage
  apply continuousOn_const.mul
  apply continuousOn_finset_sum
  intro σ _
  apply ContinuousOn.mul
  · unfold targetProduct
    exact continuousOn_finset_prod _ (fun i _ =>
      (tc_contour_continuous ht (clusterPerm σ i)).zpow₀ _ (fun _ _ => Or.inl (Units.ne_zero _)))
  · unfold weylProduct
    apply continuousOn_finset_prod
    intro j hj
    apply continuousOn_finset_prod
    intro i hi
    have hj' := mem_range.mp hj
    have hi' := (mem_range.mp hi).trans hj'
    simp only [coord,dif_pos hj',dif_pos hi',Function.comp_apply]
    exact continuousOn_const.sub ((tc_contour_continuous ht _).div
      (tc_contour_continuous ht _) (fun _ _ => Units.ne_zero _))

theorem tc_main_continuous (ht : ∀ i, OneTurn (C i)) (hf : ∀ k, n < k → f k = 0)
    {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun x => tcMain f r (contourNodes C x)) (Icc (0:Fin 8 → ℝ) 1) := by
  have hw (x : Fin 8 → ℝ) (hx : x ∈ Icc (0:Fin 8 → ℝ) 1) (i : Fin 8) :
      ‖(contourNodes C x i:ℂ)‖ < 1 := by
    rw [contourNodes,(ht i).unit_eq (show x i ∈ Icc (0:ℝ) 1 from ⟨hx.1 i,hx.2 i⟩)]
    exact ((ht i).disk (x i) ⟨hx.1 i,hx.2 i⟩).2
  let W := contourNodes C
  have htr (k : ℕ) : ContinuousOn (fun x => tracePower (W x) k) (Icc (0:Fin 8 → ℝ) 1) :=
    continuousOn_finset_sum _ fun i _ => (tc_contour_continuous ht i).pow _
  have hl : ContinuousOn (fun x => ∑ i, (r:ℂ)*Complex.log (1-(W x i:ℂ)))
      (Icc (0:Fin 8 → ℝ) 1) := by
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_const.mul
    apply (continuousOn_const.sub (tc_contour_continuous ht i)).clog
    intro x hx
    rw [Complex.mem_slitPlane_iff,Complex.sub_re,Complex.one_re]
    exact Or.inl (sub_pos.mpr ((Complex.re_le_norm _).trans_lt (hw x hx i)))
  have hp : ContinuousOn (fun x => ∑ k ∈ range n, (f (k+1):ℂ) *
      (tracePower (W x) (k+1)/(r:ℂ) - (tracePower (W x) (k+1)/(r:ℂ))^2/2))
      (Icc (0:Fin 8 → ℝ) 1) := by
    apply continuousOn_finset_sum
    intro k _
    have hv := (htr (k+1)).div_const (r:ℂ)
    exact continuousOn_const.mul (hv.sub ((hv.pow 2).div_const _))
  exact (hl.add hp).cexp.congr fun x hx => congrArg Complex.exp (tc_phase hf hr (hw x hx))

theorem tcIdeal_contour_integrable (ht : ∀ i, OneTurn (C i))
    (hd : ∀ i, ContDiffOn ℝ 1 (C i) (Icc 0 1))
    (A : Layout) (L : ℕ) (hr : 0 < A.H.length) (hf : ∀ k, n < k → f k = 0) :
    Integrable (fun x => contourJacobian C x * tcIdeal A L f (contourNodes C x)) (cubeMeasure 7) := by
  have hj : ContinuousOn (contourJacobian C) (Icc (0:Fin 8 → ℝ) 1) :=
    continuousOn_finset_prod _ fun i _ => ((ht i).jac_cont (hd i)).comp
      (continuous_apply i).continuousOn (fun _ hx => ⟨hx.1 i,hx.2 i⟩)
  have h : ContinuousOn (fun x => contourJacobian C x * tcIdeal A L f (contourNodes C x))
      (Icc (0:Fin 8 → ℝ) 1) :=
    hj.mul (continuousOn_const.mul ((tc_tailAverage_continuous ht _ _ _).mul
      (tc_main_continuous ht hf (Nat.cast_pos.mpr hr))))
  rw [← Measure.restrict_eq_self_of_ae_mem tc_cube_ae]
  exact h.integrableOn_compact isCompact_Icc

end Hopkins
