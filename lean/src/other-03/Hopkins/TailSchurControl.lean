import Hopkins.TailSchurBound

/-!
# Uniform polynomial control of the residual in all two-six cells

The exponent on the rank is read from the actual assignment. All
constants in the bound are independent of the moving saddle, rank,
and node positions under the stated disk and difference conditions.
-/
noncomputable section
namespace Hopkins
open Finset

def collisionPower (i : Finset ℕ × Finset ℕ) :=
  (collisionPairs 2 i.1).card + (collisionPairs 6 i.2).card

theorem collisionPower_eq {i : Finset ℕ × Finset ℕ} (hi : i ∈ twoSixAssignments) :
    collisionPower i + 4 = twoSixPower i := twoSix_collisions hi

theorem clusterResidual_bound (L : ℕ) (i : Finset ℕ × Finset ℕ) {a R D : ℝ}
    (ha : a < 1) (hR : 0 < R) (hD : 0 < D) (F : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (f : ℕ → ℕ) (r : ℝ) (u : Fin 2 → ℂˣ) (v : Fin 6 → ℂˣ)
        (s : ℂ) (ρ : ℝ), 0 ≤ ρ → (∀ k, (f k:ℝ) / r^2 ≤ F) →
      (∀ j, ‖((Fin.append u v j : ℂˣ):ℂ)‖ ≤ a) → (∀ j, ‖((Fin.append u v j : ℂˣ):ℂ)⁻¹‖ ≤ R) →
      CollisionControl i.1 s u D ρ → CollisionControl i.2 s v D ρ →
      ‖(s^2)^collisionPower i * clusterResidual L f r (Fin.append u v)‖ ≤
        M * ρ^collisionPower i := by
  obtain ⟨A,hA,hA'⟩ := oneRowSchur_bounded 2 (L-1) hR.le
  obtain ⟨B,hB,hB'⟩ := oneRowSchur_bounded 6 (L-3) hR.le
  let K := (1440:ℝ)⁻¹ * ((1+R)^2)^6 * A * B * Real.exp (F * (32*(1-a^2)⁻¹))
  have hK : 0 < K := by unfold K; positivity
  have h₁ : 0 < collisionBound 2 i.1 D R := by unfold collisionBound; positivity
  have h₂ : 0 < collisionBound 6 i.2 D R := by unfold collisionBound; positivity
  refine ⟨K * collisionBound 2 i.1 D R * collisionBound 6 i.2 D R, by positivity,?_⟩
  intro f r u v s ρ hρ hf hw hr hu hv
  have hu₀ (j : Fin 2) : ‖(u j:ℂ)‖ ≤ 1 := by
    simpa only [Fin.append_left] using (hw (Fin.castAdd 6 j)).trans ha.le
  have hv₀ (j : Fin 6) : ‖(v j:ℂ)‖ ≤ 1 := by
    simpa only [Fin.append_right] using (hw (Fin.natAdd 2 j)).trans ha.le
  have hu₁ (j : Fin 2) : ‖(u j:ℂ)⁻¹‖ ≤ R := by
    simpa only [Fin.append_left] using hr (Fin.castAdd 6 j)
  have hv₁ (j : Fin 6) : ‖(v j:ℂ)⁻¹‖ ≤ R := by
    simpa only [Fin.append_right] using hr (Fin.natAdd 2 j)
  let Q := (1440:ℂ)⁻¹ * crossProduct u v * oneRowSchur (fun j => (u j:ℂ)⁻¹) (L-1) *
    oneRowSchur (fun j => (v j:ℂ)⁻¹) (L-3) *
    Complex.exp (columnCoupling f r (fun j => ((Fin.append u v j : ℂˣ):ℂ)))
  have hQ : ‖Q‖ ≤ K := by
    have hc := (Complex.re_le_norm _).trans (tc_coupling_bound hf ha hw)
    have h₃ := hA' _ hu₁
    have h₄ := hB' _ hv₁
    have h₅ := clusterCross_bound hu₁ hv₀
    have h₆ := Real.exp_le_exp.mpr hc
    unfold Q K
    simp only [norm_mul,norm_inv,Complex.norm_exp,show ‖(1440:ℂ)‖ = 1440 by norm_num]
    gcongr
  have he : (s^2)^collisionPower i * clusterResidual L f r (Fin.append u v) =
      Q * ((s^2)^(collisionPairs 2 i.1).card * doubleWeyl u) *
        ((s^2)^(collisionPairs 6 i.2).card * doubleWeyl v) := by
    rw [collisionPower,pow_add,clusterResidual,tailAverage_residual]
    unfold Q schurCluster doubleWeyl
    ring
  rw [he,norm_mul,norm_mul]
  have h₃ := doubleWeyl_scaled_bound hu₀ hu₁ hu
  have h₄ := doubleWeyl_scaled_bound hv₀ hv₁ hv
  refine (mul_le_mul (mul_le_mul hQ h₃ (norm_nonneg _) hK.le) h₄ (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [collisionPower,pow_add]
  ring

end Hopkins
