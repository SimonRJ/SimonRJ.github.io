import Hopkins.TailSchurSeries
import Hopkins.TailSchurSplit

/-!
# One cluster at arbitrary nonzero complex nodes

The base product becomes a Vandermonde in reciprocal nodes times a
monomial. The extra exponent in the first coordinate consequently
alters precisely the first column of the second determinant.
-/
noncomputable section
namespace Hopkins
open Finset Matrix
variable {d : ℕ}

def invertedNodes (w : Fin d → ℂˣ) (i : Fin d) : ℂˣ := (w i)⁻¹

private theorem earlier_product (w : Fin d → ℂˣ) (j : Fin d) :
    (∏ i ∈ range j.val, (1 - coord w j.val / coord w i)) =
    ∏ i ∈ Iio j, (1 - (w j : ℂ) / (w i : ℂ)) := by
  symm
  refine prod_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (show i < j from mem_Iio.mp hi))
    (fun i _ i' _ he => Fin.ext he) ?_ ?_
  · intro i hi
    exact ⟨⟨i,(mem_range.mp hi).trans j.isLt⟩,mem_Iio.mpr (mem_range.mp hi),rfl⟩
  · intro i _
    rw [coord_fin,coord_fin]

theorem weyl_earlier_product (w : Fin d → ℂˣ) :
    weylProduct w = ∏ j, ∏ i ∈ Iio j, (1 - (w j : ℂ) / (w i : ℂ)) := by
  rw [weylProduct,prod_range]
  exact prod_congr rfl (fun i _ => earlier_product w i)

theorem weyl_alternant (w : Fin d → ℂˣ) :
    weylProduct w =
      (vandermonde (fun i => (w i : ℂ)⁻¹)).det * ∏ j, (w j : ℂ)^j.val := by
  rw [weyl_earlier_product,Matrix.det_vandermonde,prod_comm' (t := fun i : Fin d => Ioi i) (t' := univ)
      (s' := fun j : Fin d => Iio j) (fun x y => by simp), ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hs : (∏ _i ∈ Iio j, (w j : ℂ)) = (w j : ℂ)^j.val := by
    rw [prod_const,Fin.card_Iio]
  rw [← hs,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [sub_mul,inv_mul_cancel₀ (Units.ne_zero _),mul_comm,div_eq_mul_inv]

theorem weyl_permute (w : Fin d → ℂˣ) (σ : Equiv.Perm (Fin d)) :
    weylProduct (w ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (vandermonde (fun i => (w i : ℂ)⁻¹)).det * ∏ j, (w (σ j) : ℂ)^j.val := by
  rw [weyl_alternant,← Matrix.det_permute]
  rfl

theorem weyl_reciprocal (w : Fin d → ℂˣ) :
    weylProduct (invertedNodes w) =
      (vandermonde (fun i => (w i : ℂ))).det * ∏ j, ((w j : ℂ)⁻¹)^j.val := by
  rw [weyl_alternant]
  simp only [invertedNodes,Units.val_inv_eq_inv_val,inv_inv]

theorem weyl_double (w : Fin d → ℂˣ) :
    weylProduct w * weylProduct (invertedNodes w) =
      (vandermonde (fun i => (w i : ℂ)⁻¹)).det * (vandermonde (fun i => (w i : ℂ))).det := by
  rw [weyl_alternant w,weyl_reciprocal,mul_mul_mul_comm,← prod_mul_distrib]
  simp only [← mul_pow,mul_inv_cancel₀ (Units.ne_zero _),one_pow,prod_const_one,mul_one]

theorem cluster_one_row {n : ℕ} (w : Fin (n+1) → ℂˣ) (k : ℕ) :
    (∑ σ : Equiv.Perm (Fin (n+1)), (w (σ 0) : ℂ)⁻¹ ^ k * weylProduct (w ∘ σ)) =
      weylProduct w * weylProduct (invertedNodes w) * oneRowSchur (fun i => (w i : ℂ)⁻¹) k := by
  rw [weyl_double,mul_assoc,mul_comm (vandermonde (fun i => (w i : ℂ))).det,
    ← one_row_alternant,Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [weyl_permute]
  ring

end Hopkins
