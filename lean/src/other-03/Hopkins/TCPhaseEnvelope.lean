import Hopkins.TCPhaseBounds
import Hopkins.TailSchurSplit

/-!
# The exponential envelope of the actual averaged tail

The two integer powers in the averaged determinant are incorporated into
the phase with the exact ratios. The resulting cost has eight terms and
the bounded coefficient correction still contains all eight nodes. A
single gap in any one of the eight costs pays the full exponential penalty.
-/
noncomputable section
namespace Hopkins
open Finset

def tcPhaseCost (t₁ t₂ : ℕ) (f : ℕ → ℕ) (r : ℝ) (w : Fin 8 → ℂˣ) : ℝ :=
  ∑ i, cost (columnPhase f r) ((↑(if i.val < 2 then t₁ else t₂):ℝ) / r) (w i)

def tcPhaseConstant (L : ℕ) (a R F : ℝ) : ℝ :=
  R^(2*L-4)*(1+R)^28 * Real.exp (F * (32 * (1-a^2)⁻¹))

theorem tc_phase_constant_pos (L : ℕ) (a F : ℝ) {R : ℝ} (hR : 0 < R) :
    0 < tcPhaseConstant L a R F := by unfold tcPhaseConstant; positivity

variable {t₁ t₂ L : ℕ} {r a R F : ℝ} {f : ℕ → ℕ} {w : Fin 8 → ℂˣ}

private theorem tc_single_cost (hr : 0 < r) (t : ℕ) (z : ℂˣ) (g : ℂ → ℂ) :
    ‖((z:ℂ)^t)⁻¹‖ * Real.exp (((r:ℂ)*g z).re) =
      Real.exp (r*cost g ((t:ℝ)/r) z) := by
  have hz : 0 < ‖(z:ℂ)‖ := norm_pos_iff.mpr z.ne_zero
  have he : r*cost g ((t:ℝ)/r) z = -((t:ℝ)*Real.log ‖(z:ℂ)‖) + r*(g z).re := by
    rw [cost,mul_sub,← mul_assoc,mul_div_cancel₀ _ hr.ne']
    ring
  rw [he,Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hz,norm_inv,norm_pow,
    Complex.re_ofReal_mul]

theorem tc_phase_envelope (t₁ t₂ L : ℕ) (hL : 3 ≤ L) (f : ℕ → ℕ)
    (hr : 0 < r) (w : Fin 8 → ℂˣ) :
    ‖tailAverage t₁ t₂ L w * Complex.exp ((∑ i, (r:ℂ)*columnPhase f r (w i)) +
      columnCoupling f r (fun i => (w i:ℂ)))‖ =
    ‖tailAverage 0 0 L w‖ * Real.exp (r*tcPhaseCost t₁ t₂ f r w +
      (columnCoupling f r (fun i => (w i:ℂ))).re) := by
  rw [tailAverage_decompose t₁ t₂ L hL w,norm_mul,norm_mul,norm_prod,Complex.norm_exp,
    Complex.add_re,Complex.re_sum,Real.exp_add,Real.exp_sum,mul_comm _ ‖tailAverage 0 0 L w‖,
    mul_assoc,← mul_assoc (∏ i, _),← prod_mul_distrib,Real.exp_add,
    tcPhaseCost,mul_sum,Real.exp_sum]
  simp only [tc_single_cost hr]

theorem tc_phase_bound (t₁ t₂ : ℕ) (hL : 3 ≤ L) (hr : 0 < r)
    (hf : ∀ k : ℕ, (f k:ℝ) / r^2 ≤ F) (ha : a < 1)
    (hw : ∀ i, ‖(w i:ℂ)‖ ≤ a) (hR : ∀ i, ‖(w i:ℂ)⁻¹‖ ≤ R) :
    ‖tailAverage t₁ t₂ L w * Complex.exp ((∑ i, (r:ℂ)*columnPhase f r (w i)) +
      columnCoupling f r (fun i => (w i:ℂ)))‖ ≤ tcPhaseConstant L a R F *
      Real.exp (r*tcPhaseCost t₁ t₂ f r w) := by
  have hc := (Complex.re_le_norm _).trans (tc_coupling_bound hf ha hw)
  rw [tc_phase_envelope _ _ _ hL f hr,Real.exp_add,tcPhaseConstant,mul_assoc,
    mul_comm (Real.exp (r * tcPhaseCost _ _ _ _ _))]
  exact mul_le_mul (tc_average_bound hL hR (fun i => (hw i).trans ha.le))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) (Real.exp_pos _).le)
    (by positivity) ((norm_nonneg _).trans (tc_average_bound hL hR (fun i => (hw i).trans ha.le)))

theorem tc_cost_gap {A B δ : ℝ}
    (h : ∀ i : Fin 8, cost (columnPhase f r) ((↑(if i.val < 2 then t₁ else t₂):ℝ)/r) (w i)
      ≤ if i.val < 2 then A else B)
    (hgap : ∃ i : Fin 8, cost (columnPhase f r) ((↑(if i.val < 2 then t₁ else t₂):ℝ)/r) (w i)
      ≤ (if i.val < 2 then A else B) - δ) :
    tcPhaseCost t₁ t₂ f r w ≤ 2*A + 6*B - δ := by
  obtain ⟨i,hi⟩ := hgap
  let H (i : Fin 8) := if i.val < 2 then A else B
  have hsum : ∑ i, H i = 2*A+6*B := by
    rw [Fin.sum_univ_eight]
    simp only [H, if_pos (show (0 : Fin 8).val < 2 by decide),
      if_pos (show (1 : Fin 8).val < 2 by decide),
      if_neg (show ¬ (2 : Fin 8).val < 2 by decide),
      if_neg (show ¬ (3 : Fin 8).val < 2 by decide),
      if_neg (show ¬ (4 : Fin 8).val < 2 by decide),
      if_neg (show ¬ (5 : Fin 8).val < 2 by decide),
      if_neg (show ¬ (6 : Fin 8).val < 2 by decide),
      if_neg (show ¬ (7 : Fin 8).val < 2 by decide)]
    ring
  let u (j : Fin 8) := cost (columnPhase f r) ((↑(if j.val < 2 then t₁ else t₂):ℝ)/r) (w j)
  have hx : δ ≤ H i - u i := by
    change u i ≤ H i - δ at hi
    linarith only [hi]
  have htotal := hx.trans (single_le_sum (s := univ) (f := fun j => H j - u j)
    (fun j _ => sub_nonneg.mpr (h j)) (mem_univ i))
  rw [sum_sub_distrib,hsum] at htotal
  change ∑ j, u j ≤ 2*A + 6*B - δ
  linarith only [htotal]

end Hopkins
