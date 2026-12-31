import Hopkins.TCBox
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Exact rescaling of one peak box

The change of variables is affine, with diagonal entries equal to the
inverse speed divided by the square root of rank. Its determinant
supplies the common fourth inverse power of the rank.
-/
noncomputable section
namespace Hopkins
open Set Finset MeasureTheory Filter Topology

variable {t s ε r : ℝ} {p : Finset ℕ × Finset ℕ} {v : Fin 8 → ℝ}

private def tcLocalLinear (v : Fin 8 → ℝ) (r : ℝ) : (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  (Matrix.toLin' (Matrix.diagonal (fun i => (v i * Real.sqrt r)⁻¹))).toContinuousLinearMap

private theorem tc_diag_det {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.toLin' (Matrix.diagonal d)).toContinuousLinearMap.det = ∏ i, d i := by
  rw [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_diagonal]

private theorem tcLocalLinear_det (v : Fin 8 → ℝ) (hr : 0 < r) :
    (tcLocalLinear v r).det = ((∏ i, v i) * r^4)⁻¹ := by
  rw [tcLocalLinear,tc_diag_det,Finset.prod_inv_distrib,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,
    show Real.sqrt r ^ 8 = (Real.sqrt r ^ 2)^4 by ring,Real.sq_sqrt hr.le]

private theorem tcLocalPoint_hasFDeriv (t s ε : ℝ) (p : Finset ℕ × Finset ℕ)
    (v : Fin 8 → ℝ) (r : ℝ) :
    ∀ x ∈ tcLocalBox ε v r, HasFDerivWithinAt (tcLocalPoint t s p v r)
      (tcLocalLinear v r) (tcLocalBox ε v r) x := by
  have he : tcLocalPoint t s p v r = fun x => tcCenter t s p + tcLocalLinear v r x := by
    funext x i
    change tcCenter t s p i + x i / v i / Real.sqrt r = tcCenter t s p i +
      Matrix.toLin' (Matrix.diagonal (fun i => (v i * Real.sqrt r)⁻¹)) x i
    rw [Matrix.toLin'_apply,Matrix.mulVec_diagonal,div_div,
      div_eq_inv_mul]
  rw [he]
  exact fun _ _ => ((tcLocalLinear v r).hasFDerivAt.const_add _).hasFDerivWithinAt

theorem tcLocalPoint_injective (t s : ℝ) (p : Finset ℕ × Finset ℕ)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) :
    Function.Injective (tcLocalPoint t s p v r) := by
  intro x y he
  funext i
  have hi := congrFun he i
  unfold tcLocalPoint at hi
  rw [add_right_inj,div_left_inj' (Real.sqrt_pos.mpr hr).ne',div_left_inj' (hv i).ne'] at hi
  exact hi

theorem tcLocalPoint_image (t s ε : ℝ) (p : Finset ℕ × Finset ℕ)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) :
    tcLocalPoint t s p v r '' tcLocalBox ε v r = tcCell t s ε p := by
  refine Set.Subset.antisymm (image_subset_iff.mpr fun _ hx => tcLocalPoint_mem t s p hx) ?_
  intro y hy
  let x := fun i => (y i - tcCenter t s p i) * Real.sqrt r * v i
  have he (i : Fin 8) : x i / v i / Real.sqrt r = y i - tcCenter t s p i := by
    unfold x
    rw [mul_div_cancel_right₀ _ (hv i).ne',
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hr).ne']
  refine ⟨x,?_,?_⟩
  · intro i
    rw [he]
    exact hy i
  · funext i
    rw [tcLocalPoint,he,add_sub_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tc_cell_rescale (h : TCSeparated t s ε) (p : Finset ℕ × Finset ℕ)
    (hv : ∀ i, 0 < v i) (hr : 0 < r) (F : (Fin 8 → ℝ) → E) :
    (∫ x in tcCell t s ε p, F x ∂cubeMeasure 7) =
      ((∏ i, v i) * r^4)⁻¹ • ∫ x in tcLocalBox ε v r, F (tcLocalPoint t s p v r x) := by
  rw [h.cube_restrict,← tcLocalPoint_image t s ε p hv hr,
    integral_image_eq_integral_abs_det_fderiv_smul volume (tcLocalBox_measurable ε v r)
      (tcLocalPoint_hasFDeriv t s ε p v r) (tcLocalPoint_injective t s p hv hr).injOn F]
  simp only [tcLocalLinear_det _ hr,abs_of_pos (inv_pos.mpr
    (mul_pos (prod_pos fun i _ => hv i) (pow_pos hr 4))),integral_smul]

theorem tc_cell_integrable (h : TCSeparated t s ε) (p : Finset ℕ × Finset ℕ)
    (hv : ∀ i, 0 < v i) (hr : 0 < r)
    {F : (Fin 8 → ℝ) → E} (hF : Integrable F (cubeMeasure 7)) :
    IntegrableOn (fun x => F (tcLocalPoint t s p v r x)) (tcLocalBox ε v r) := by
  have hi : IntegrableOn F (tcCell t s ε p) (cubeMeasure 7) := hF.integrableOn
  rw [IntegrableOn,h.cube_restrict,← IntegrableOn,← tcLocalPoint_image t s ε p hv hr,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (tcLocalBox_measurable ε v r)
      (tcLocalPoint_hasFDeriv t s ε p v r) (tcLocalPoint_injective t s p hv hr).injOn F] at hi
  have hne : |(tcLocalLinear v r).det| ≠ 0 := by
    rw [tcLocalLinear_det _ hr]
    exact (abs_pos.mpr (inv_pos.mpr
      (mul_pos (prod_pos fun i _ => hv i) (pow_pos hr 4))).ne').ne'
  exact (integrable_smul_iff hne _).mp hi

theorem tcLocalBox_eventually {ι : Type*} {l : Filter ι} {R : ι → ℝ}
    (hε : 0 < ε) (v : Fin 8 → ℝ) (hR : Tendsto R l atTop) (x : Fin 8 → ℝ) :
    ∀ᶠ j in l, x ∈ tcLocalBox ε v (R j) := by
  apply eventually_all.mpr
  intro i
  have hs : Tendsto (fun j => Real.sqrt (R j)) l atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hR.eventually (eventually_ge_atTop (b^2))] with j hj
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hj)
  have ht := (hs.const_div_atTop (x i / v i)).abs
  rw [abs_zero] at ht
  exact ht.eventually (gt_mem_nhds hε)

end Hopkins
