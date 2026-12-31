import Hopkins.TailSchurPairs
import Hopkins.TailSchurColumn
import Hopkins.TCPhaseBounds

/-!
# Vandermonde bounds for every assignment

The pair estimate uses a common bound for the squares of all scaled
same-saddle differences. Opposite pairs and the one-row Schur
polynomials are bounded independently on the closed annulus.
-/
noncomputable section
namespace Hopkins
open Finset Filter Topology

variable {d e : ℕ} {R D ρ : ℝ} {s : ℂ} {S : Finset ℕ}

theorem oneRowSchur_bounded (d k : ℕ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Fin d → ℂ, (∀ i, ‖x i‖ ≤ R) → ‖oneRowSchur x k‖ ≤ M := by
  have hc : Continuous (fun x : Fin d → ℂ => oneRowSchur x k) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact one_row_continuous_limit (x:=fun y => y)
      (fun i => (continuous_apply i).tendsto x) k
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Fin d → ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|M|+1,by positivity,fun x hx => ?_⟩
  exact (hM x (by rw [Metric.mem_closedBall,dist_zero_right]
                  exact (pi_norm_le_iff_of_nonneg hR).mpr hx)).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem node_ratio_bound {a b : ℂ} (ha : ‖a⁻¹‖ ≤ R) (hb : ‖b‖ ≤ 1) :
    ‖1-b/a‖ ≤ 1+R := by
  apply (norm_sub_le _ _).trans
  rw [norm_one,div_eq_mul_inv,norm_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ha)

theorem clusterCross_bound {u : Fin d → ℂˣ} {v : Fin e → ℂˣ}
    (hu : ∀ i, ‖(u i:ℂ)⁻¹‖ ≤ R) (hv : ∀ j, ‖(v j:ℂ)‖ ≤ 1) :
    ‖crossProduct u v‖ ≤ ((1+R)^d)^e := by
  have he : ((1+R)^d)^e = ∏ _j : Fin e, ∏ _i : Fin d, (1+R) := by simp
  rw [he,crossProduct,norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro j _
  rw [norm_prod]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => node_ratio_bound (hu i) (hv j))

theorem weylPair_scaled_bound {a b : ℂˣ}
    (ha : ‖(a:ℂ)⁻¹‖ ≤ R) (hb : ‖(b:ℂ)⁻¹‖ ≤ R) (hd : ‖s*((a:ℂ)-b)‖^2 ≤ D*ρ) :
    ‖s^2 * weylPair a b‖ ≤ D*R^2*ρ := by
  have h : ‖(a:ℂ)⁻¹‖ * ‖(b:ℂ)⁻¹‖ ≤ R^2 := by
    rw [sq]
    exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [weylPair_scaled,div_eq_mul_inv,mul_inv,norm_mul,norm_neg,norm_pow,norm_mul ((a:ℂ)⁻¹)]
  refine (mul_le_mul hd h (by positivity) ((sq_nonneg _).trans hd)).trans_eq ?_
  ring

def collisionBound (d : ℕ) (S : Finset ℕ) (D R : ℝ) : ℝ :=
  ((1+R)^2)^(gaussianPairs d \ collisionPairs d S).card * (D*R^2)^(collisionPairs d S).card

def CollisionControl (S : Finset ℕ) (s : ℂ) (w : Fin d → ℂˣ) (D ρ : ℝ) : Prop :=
  ∀ p ∈ collisionPairs d S, ‖s*((w p.1:ℂ)-w p.2)‖^2 ≤ D*ρ

theorem doubleWeyl_scaled_bound {w : Fin d → ℂˣ}
    (hw : ∀ i, ‖(w i:ℂ)‖ ≤ 1) (hr : ∀ i, ‖(w i:ℂ)⁻¹‖ ≤ R)
    (hd : CollisionControl S s w D ρ) :
    ‖(s^2)^(collisionPairs d S).card * doubleWeyl w‖ ≤
      collisionBound d S D R * ρ^(collisionPairs d S).card := by
  let T := collisionPairs d S
  have hT : T ⊆ gaussianPairs d := filter_subset _ _
  let V := fun p : Fin d × Fin d => weylPair (w p.1) (w p.2)
  have h1 : ‖∏ p ∈ gaussianPairs d \ T, V p‖ ≤
      ((1+R)^2)^(gaussianPairs d \ T).card := by
    rw [norm_prod,← prod_const]
    apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro p _
    dsimp only [V]
    rw [weylPair,norm_mul,sq]
    have h := node_ratio_bound (hr p.1) (hw p.2)
    exact mul_le_mul h (node_ratio_bound (hr p.2) (hw p.1))
      (norm_nonneg _) ((norm_nonneg _).trans h)
  have h2 : ‖(s^2)^T.card * ∏ p ∈ T, V p‖ ≤ (D*R^2*ρ)^T.card := by
    rw [← prod_const,← prod_mul_distrib,norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun p hp =>
      weylPair_scaled_bound (hr p.1) (hr p.2) (hd p hp))
  rw [doubleWeyl,weyl_gaussian_product,← prod_sdiff hT,mul_left_comm,norm_mul]
  exact (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq
    (by rw [mul_pow,← mul_assoc]; rfl)

end Hopkins
