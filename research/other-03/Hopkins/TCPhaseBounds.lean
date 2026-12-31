import Hopkins.TCPhase
import Hopkins.CenteredIntegral

/-!
# Uniform bounds for the bounded factors of the two-cluster integral

All constant factors below are independent of the rank when the
normalised coefficients and the annulus are bounded uniformly.
-/
noncomputable section
namespace Hopkins
open Finset

theorem tc_target_bound {m : ℕ} (row : List ℕ) (he : row.length = m)
    {w : Fin m → ℂˣ} {R : ℝ} (hR : ∀ i, ‖(w i:ℂ)⁻¹‖ ≤ R) :
    ‖targetProduct row w‖ ≤ R ^ row.sum := by
  have hs : (∑ i : Fin m, row[i.val]?.getD 0) = row.sum := by
    subst m
    rw [← List.sum_ofFn]
    have he' : (fun i : Fin row.length => row[i.val]?.getD 0) = row.get := by
      funext i
      simp [List.getElem?_eq_getElem i.isLt]
    rw [he',List.ofFn_get]
  rw [targetProduct,norm_prod,← hs,← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  simp only [OPAC038.Character.target,Int.ofNat_eq_coe,zpow_neg,zpow_natCast,← inv_pow,
    norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hR i) _

theorem tc_weyl_bound {w : Fin 8 → ℂˣ} {R : ℝ}
    (hR : ∀ i, ‖(w i:ℂ)⁻¹‖ ≤ R) (hw : ∀ i, ‖(w i:ℂ)‖ ≤ 1) :
    ‖weylProduct w‖ ≤ (1+R)^28 := by
  have he : (∏ j ∈ range 8, ∏ _i ∈ range j, (1+R)) = (1+R)^28 := by
    simp only [prod_const,card_range]
    rw [prod_pow_eq_pow_sum (range 8) (fun n => n) (1+R),sum_range_id]
  rw [← he,weylProduct,norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro j hj
  have hj' := mem_range.mp hj
  rw [norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro i hi
  have hi' := (mem_range.mp hi).trans hj'
  apply (norm_sub_le _ _).trans
  rw [norm_one,div_eq_mul_inv,norm_mul,coord,dif_pos hj',coord,dif_pos hi']
  exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (hR _))

theorem tc_average_bound {L : ℕ} (hL : 3 ≤ L) {w : Fin 8 → ℂˣ} {R : ℝ}
    (hR : ∀ i, ‖(w i:ℂ)⁻¹‖ ≤ R) (hw : ∀ i, ‖(w i:ℂ)‖ ≤ 1) :
    ‖tailAverage 0 0 L w‖ ≤ R^(2*L-4)*(1+R)^28 := by
  rw [tailAverage,norm_mul,norm_inv]
  have ha : ‖(1440:ℂ)‖ = 1440 := by norm_num
  rw [ha]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity))
  have hb (σ : ClusterPerm) :
      ‖targetProduct (tail 0 0 L) (w ∘ clusterPerm σ) * weylProduct (w ∘ clusterPerm σ)‖ ≤
        R^(2*L-4)*(1+R)^28 := by
    rw [norm_mul]
    have h₁ := tc_target_bound (tail 0 0 L) rfl (w := w ∘ clusterPerm σ) (fun i => hR _)
    have h₂ := tc_weyl_bound (w := w ∘ clusterPerm σ) (fun i => hR _) (fun i => hw _)
    simp only [tail_sum 0 0 hL,tailDegree,Nat.mul_zero,Nat.zero_add] at h₁
    exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)
  exact (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => hb i))
    (by positivity : (0:ℝ) ≤ 1440⁻¹)).trans_eq (by
      rw [sum_const,card_univ,clusterPerm_card,nsmul_eq_mul]
      norm_num
      ring)

theorem tc_coupling_bound {f : ℕ → ℕ} {r F a : ℝ} {w : Fin 8 → ℂˣ}
    (hf : ∀ k : ℕ, (f k:ℝ) / r^2 ≤ F) (ha : a < 1) (hw : ∀ i, ‖(w i:ℂ)‖ ≤ a) :
    ‖columnCoupling f r (fun i => (w i:ℂ))‖ ≤ F * (32 * (1-a^2)⁻¹) := by
  have ha' := (norm_nonneg _).trans (hw 0)
  have hF : 0 ≤ F := le_trans (by positivity) (hf 0)
  apply tsum_of_norm_bounded (((hasSum_geometric_of_lt_one (sq_nonneg a)
    (by nlinarith)).mul_left 32).mul_left F)
  intro k
  rw [norm_mul,Complex.norm_real]
  have hb : ‖columnCouplingCoeff f r k‖ ≤ F := by
    rw [columnCouplingCoeff_eq]
    split
    · rwa [norm_zero]
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hf k
  exact mul_le_mul hb (couplingKernel_bound hw k) (norm_nonneg _) hF

end Hopkins
