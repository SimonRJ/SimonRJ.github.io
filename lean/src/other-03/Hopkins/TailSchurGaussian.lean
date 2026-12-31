import Hopkins.TailSchurCell
import Hopkins.TCBox

/-!
# An integrable Gaussian times a power of the squared radius

The coordinates can be scaled at different speeds. The majorant is
independent of the rank and is integrated on the full real space.
-/
noncomputable section
namespace Hopkins
open Finset MeasureTheory Real

def cellDensity (δ : ℝ) (k : ℕ) (v x : Fin 8 → ℝ) :=
  cellRadius v x ^ k * exp (-δ * cellRadius v x)

theorem cellDensity_nonneg (δ : ℝ) (k : ℕ) (v x : Fin 8 → ℝ) :
    0 ≤ cellDensity δ k v x :=
  mul_nonneg (pow_nonneg (cellRadius_nonneg _ _) _) (exp_pos _).le

theorem cellDensity_integrable {δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {v : Fin 8 → ℝ} (hv : ∀ i, 0 < v i) :
    Integrable (cellDensity δ k v) := by
  have hi := Integrable.fintype_prod (f := fun (i : Fin 8) (t : ℝ) =>
    exp (-(δ/2 / (v i)^2) * t^2)) (fun i =>
      integrable_exp_neg_mul_sq (by have := hv i; positivity : 0 < δ/2 / (v i)^2))
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hc : Continuous (cellDensity δ k v) := by
    unfold cellDensity cellRadius gaussianRadius
    fun_prop
  apply (hi.const_mul ((2/δ)^k * (k.factorial:ℝ))).mono' hc.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (cellDensity_nonneg _ _ _ _),cellDensity,← Real.exp_sum]
  let r := cellRadius v x
  have hr : 0 ≤ r := cellRadius_nonneg _ _
  have he : (∑ i, -(δ/2 / (v i)^2) * x i ^ 2) = δ/2*r + -δ*r := by
    rw [show δ/2*r + -δ*r = -(δ/2)*r by ring]
    unfold r cellRadius gaussianRadius
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [div_pow]
    ring
  have hb : r^k ≤ (2/δ)^k * (exp (δ/2*r) * (k.factorial:ℝ)) := by
    have hp := (div_le_iff₀ hf).mp (pow_div_factorial_le_exp _ (by positivity : 0 ≤ δ/2*r) k)
    refine (le_of_eq (show r^k = (2/δ)^k * (δ/2*r)^k by
      rw [← mul_pow,← mul_assoc,show (2:ℝ)/δ*(δ/2)=1 by field_simp,one_mul])).trans ?_
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  rw [he,Real.exp_add]
  refine (mul_le_mul_of_nonneg_right hb (exp_pos (-δ*r)).le).trans_eq ?_
  ring

theorem TCSeparated.dist_times_rank {t s ε r : ℝ} {v x : Fin 8 → ℝ}
    (he : TCSeparated t s ε) (p : Finset ℕ × Finset ℕ) (hr : 0 < r)
    (hx : x ∈ tcLocalBox ε v r) :
    r * tcBoxDist t s (tcLocalPoint t s p v r x) = cellRadius v x := by
  rw [he.dist_local p hx,mul_sum]
  unfold cellRadius gaussianRadius
  refine sum_congr rfl fun i _ => ?_
  rw [div_pow,Real.sq_sqrt hr.le,mul_div_cancel₀ _ hr.ne']

end Hopkins
