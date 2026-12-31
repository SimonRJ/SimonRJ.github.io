import Hopkins.TCPhaseEnvelope
import Hopkins.LeadingScale

/-!
# Costs on the peak contours and the loss from a fixed height gap

The estimate controls an absolute integral and retains the positive
Gaussian scale. Its hypotheses include the cost gap, a common annulus
and a Jacobian or other amplitude bound. The gap can be in any one
coordinate and need not come from the same coordinate at all points.
-/
noncomputable section
namespace Hopkins
open Set Filter Topology MeasureTheory

variable {t₁ t₂ L : ℕ} {r a R F δ H D : ℝ} {f : ℕ → ℕ}
variable {w : Fin 8 → ℂˣ} {u v : ℝ} {z₁ z₂ : ℂ}

theorem PeakWitness.cost_bound {g : ℂ → ℂ} {p : ℝ}
    (ha : PeakWitness g p u z₁) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    cost g p (ha.curve s) ≤ cost g p z₁ := by
  obtain ⟨t,_,hz,_,_,_,_,he,hgap⟩ := ha.curve_spec.2.2.2
  by_cases h : s = t
  · rw [h,hz]
  by_cases h' : s = 1-t
  · rw [h',he]
  exact (hgap s hs h h').le

theorem tc_cost_on_contours
    (h₁ : PeakWitness (columnPhase f r) ((t₁:ℝ)/r) u z₁)
    (h₂ : PeakWitness (columnPhase f r) ((t₂:ℝ)/r) v z₂)
    {x : Fin 8 → ℝ} (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (i : Fin 8) :
    cost (columnPhase f r) ((↑(if i.val < 2 then t₁ else t₂):ℝ)/r)
      (contourNodes (peakContours h₁ h₂) x i) ≤
       if i.val < 2 then cost (columnPhase f r) ((t₁:ℝ)/r) z₁
          else cost (columnPhase f r) ((t₂:ℝ)/r) z₂ := by
  by_cases h : i.val < 2
  · simp only [contourNodes,peakContours,if_pos h,h₁.curve_spec.1.unit_eq (hx i)]
    exact h₁.cost_bound (hx i)
  · simp only [contourNodes,peakContours,if_neg h,h₂.curve_spec.1.unit_eq (hx i)]
    exact h₂.cost_bound (hx i)

theorem tc_total_cost_on_contours
    (h₁ : PeakWitness (columnPhase f r) ((t₁:ℝ)/r) u z₁)
    (h₂ : PeakWitness (columnPhase f r) ((t₂:ℝ)/r) v z₂)
    {x : Fin 8 → ℝ} (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    tcPhaseCost t₁ t₂ f r (contourNodes (peakContours h₁ h₂) x) ≤
       2*cost (columnPhase f r) ((t₁:ℝ)/r) z₁ + 6*cost (columnPhase f r) ((t₂:ℝ)/r) z₂ := by
  have ht := tc_cost_on_contours h₁ h₂ hx
  simpa only [sub_zero] using tc_cost_gap (δ := 0) ht ⟨0,by rw [sub_zero]; exact ht 0⟩

def tcGapRatio (C δ r : ℝ) : ℝ :=
  C / twoSixGaussian * (r^10 * Real.exp (-δ*r))

theorem tc_gap_ratio_limit (C : ℝ) (hδ : 0 < δ) :
    Tendsto (tcGapRatio C δ) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(10:ℕ)) δ hδ).const_mul
    (C/twoSixGaussian)
  simpa only [tcGapRatio,Real.rpow_natCast,mul_zero] using h

theorem tc_gap_rank_limit [Palette] (C : ℝ) (hδ : 0 < δ) (q : ℕ) (hq : 1 ≤ q)
    (L : ℕ) (hL : 3 ≤ L) (j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => tcGapRatio C δ (paperRank q L j n)) atTop (𝓝 0) :=
  (tc_gap_ratio_limit C hδ).comp (tendsto_natCast_atTop_atTop.comp
    (paper_layout_rank_grows q hq L hL j hj))

theorem tc_phase_gap (t₁ t₂ : ℕ) (hL : 3 ≤ L) (hr : 0 < r)
    (hf : ∀ k : ℕ, (f k:ℝ) / r^2 ≤ F) (ha : a < 1)
    (hw : ∀ i, ‖(w i:ℂ)‖ ≤ a) (hR : ∀ i, ‖(w i:ℂ)⁻¹‖ ≤ R)
    (hgap : tcPhaseCost t₁ t₂ f r w ≤ H - δ) :
    ‖tailAverage t₁ t₂ L w * Complex.exp ((∑ i, (r:ℂ)*columnPhase f r (w i)) +
      columnCoupling f r (fun i => (w i:ℂ)))‖ ≤ tcPhaseConstant L a R F *
      Real.exp (r*(H-δ)) := by
  have hp := (norm_pos_iff.mpr (inv_ne_zero (w 0).ne_zero)).trans_le (hR 0)
  exact (tc_phase_bound t₁ t₂ hL hr hf ha hw hR).trans
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgap hr.le))
      (tc_phase_constant_pos L a F hp).le)

theorem tc_gap_rescale (hr : 0 < r) (C δ H : ℝ) (d : ℕ) :
    r^d * (C * Real.exp (r*(H-δ))) =
      tcGapRatio C δ r * (twoSixGaussian * r^d / r^10 * Real.exp (r*H)) := by
  rw [tcGapRatio,show r*(H-δ) = -δ*r+r*H by ring,Real.exp_add]
  have hg := twoSixGaussian_pos
  field_simp
  ring

/-- Absolute contribution of any fixed-gap region. The coefficient J
may include any already bounded extra multiplicative correction. -/
theorem tc_off_gap_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Set Ω} {W : Ω → Fin 8 → ℂˣ} {J : Ω → ℂ}
    (t₁ t₂ : ℕ) (hL : 3 ≤ L) (hr : 0 < r) (d : ℕ)
    (hf : ∀ k : ℕ, (f k:ℝ) / r^2 ≤ F) (ha : a < 1) (hR : 0 < R) (hD : 0 ≤ D)
    (hw : ∀ x ∈ S, ∀ i, ‖(W x i:ℂ)‖ ≤ a)
    (hw' : ∀ x ∈ S, ∀ i, ‖(W x i:ℂ)⁻¹‖ ≤ R)
    (hJ : ∀ x ∈ S, ‖J x‖ ≤ D)
    (hgap : ∀ x ∈ S, tcPhaseCost t₁ t₂ f r (W x) ≤ H - δ) :
    r^d * (∫ x in S, ‖J x * (tailAverage t₁ t₂ L (W x) *
      Complex.exp ((∑ i, (r:ℂ)*columnPhase f r (W x i)) +
        columnCoupling f r (fun i => (W x i:ℂ))))‖ ∂μ) ≤
      tcGapRatio (D*tcPhaseConstant L a R F) δ r *
        (twoSixGaussian * r^d / r^10 * Real.exp (r*H)) := by
  let K := D*tcPhaseConstant L a R F * Real.exp (r*(H-δ))
  let G (x : Ω) := J x * (tailAverage t₁ t₂ L (W x) *
      Complex.exp ((∑ i, (r:ℂ)*columnPhase f r (W x i)) +
        columnCoupling f r (fun i => (W x i:ℂ))))
  have hc := tc_phase_constant_pos L a F hR
  have hK : 0 ≤ K := by unfold K; positivity
  have h (x : Ω) (hx : x ∈ S) : ‖‖G x‖‖ ≤ K := by
    unfold G
    rw [norm_norm,norm_mul]
    unfold K
    rw [mul_assoc]
    exact mul_le_mul (hJ x hx) (tc_phase_gap t₁ t₂ hL hr hf ha (hw x hx)
      (hw' x hx) (hgap x hx)) (norm_nonneg _) hD
  have h' := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ S) h
  have ht := (le_abs_self (∫ x in S, ‖G x‖ ∂μ)).trans
    (h'.trans (mul_le_of_le_one_right hK measureReal_le_one))
  rw [← tc_gap_rescale hr]
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg hr.le _)

end Hopkins
