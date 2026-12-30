import Hopkins.CenteredIntegral

/-!
# Separating the two moving powers in the tail average

Every permutation used preserves both base lengths. In particular
the residual kernel on the saddle contours is fixed as the rank grows.
-/
noncomputable section
namespace Hopkins
open OPAC038 Finset

private theorem target_tail_offsets (t₁ t₂ L : ℕ) (hL : 3 ≤ L) (i : Fin 8) :
    ((tail t₁ t₂ L)[i.val]?).getD 0 =
    (if i.val < 2 then t₁ else t₂) + ((tail 0 0 L)[i.val]?).getD 0 := by
  fin_cases i <;> simp [tail] <;> omega

private theorem target_tail_moving (t₁ t₂ L : ℕ) (hL : 3 ≤ L) (w : Fin 8 → ℂˣ) :
    targetProduct (tail t₁ t₂ L) w =
    (∏ i, ((w i:ℂ)^(if i.val < 2 then t₁ else t₂))⁻¹)*targetProduct (tail 0 0 L) w := by
  rw [targetProduct,targetProduct,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Character.target,Int.ofNat_eq_coe,zpow_neg,zpow_natCast]
  rw [target_tail_offsets _ _ L hL i,pow_add,mul_inv]

theorem clusterPerm_slot (σ : ClusterPerm) (i : Fin 8) :
    (clusterPerm σ i).val < 2 ↔ i.val < 2 := by
  refine Fin.addCases (m:=2) (n:=6) (fun j => ?_) (fun j => ?_) i
  · rw [clusterPerm_left]
    exact iff_of_true (σ.1 j).isLt j.isLt
  · rw [clusterPerm_right]
    change 2+(σ.2 j).val < 2 ↔ 2+j.val < 2
    omega

theorem tailAverage_decompose (t₁ t₂ L : ℕ) (hL : 3 ≤ L) (w : Fin 8 → ℂˣ) :
    tailAverage t₁ t₂ L w =
    (∏ i, ((w i:ℂ)^(if i.val < 2 then t₁ else t₂))⁻¹)*tailAverage 0 0 L w := by
  unfold tailAverage
  rw [mul_left_comm _ (1440:ℂ)⁻¹]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [target_tail_moving _ _ _ hL, mul_assoc]
  congr 1
  exact (show (∏ i, (((w ∘ clusterPerm σ) i:ℂ)^(if i.val < 2 then t₁ else t₂))⁻¹) =
      (∏ i, ((w (clusterPerm σ i):ℂ)^(if (clusterPerm σ i).val < 2 then t₁ else t₂))⁻¹)
      from by simp only [Function.comp_apply,clusterPerm_slot]).trans
      (Equiv.prod_comp (clusterPerm σ) (fun i => ((w i:ℂ)^(if i.val < 2 then t₁ else t₂))⁻¹))

end Hopkins
