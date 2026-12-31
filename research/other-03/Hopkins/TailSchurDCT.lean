import Hopkins.TailSchurEstimate
import Hopkins.TCCellDefs
import Hopkins.TCBoxRescale

/-!
# Integrable majorant and vanishing of every unbalanced assignment

After division by the actual positive saddle scale, the extra power
of the rank is exactly the excess number of same-saddle pairs. The
proof applies to arbitrary fixed positive coordinate speeds.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory OPAC038 OPAC038.Singletons

private theorem cell_scale_ineq {r V G E B J : ℝ} {c d : ℕ} (hr : 0 < r) (hV : 0 < V)
    (hG : 0 < G) (hE : 0 < E) (hc : 6 ≤ c) (h : r^c * J ≤ B * r^d * E) :
    J / (V*r^4 * (G*r^d/r^10*E)) * r^(c-6) ≤ B / (V*G) := by
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ V*G/r^6)
  rw [show c = c-6+6 by omega,pow_add] at h'
  convert h' using 1 <;> field_simp <;> ring

namespace MovingSignData

variable [Palette]
variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ} {t s ρ R D δ ε : ℝ}
  {p : Finset ℕ × Finset ℕ} {V : Fin 8 → ℝ}
  (h : MovingSignData x q L j u v m f a b z w d)

theorem rescaled_collision_power (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hf : ∀ i, f i ∈ columns (m i))
    (hl : ProfileLimit (stretch Limit.alpha) x m f)
    (hc : h.RegularContours t s ρ R D δ) (hρ : ρ < 1) (hR : 0 < R)
    (hD : 0 < D) (hδ : 0 < δ) (he : TCSeparated t s ε)
    (hp : p ∈ twoSixAssignments) (hV : ∀ k, 0 < V k) :
    ∃ B : (Fin 8 → ℝ) → ℝ, Integrable B ∧ ∀ᶠ i in atTop,
      ∀ y ∈ tcLocalBox ε V (paperRank q L j (m i)),
      ‖h.rescaled t s p V i y‖ * (paperRank q L j (m i):ℝ)^(collisionPower p - 6) ≤ B y := by
  obtain ⟨F,hF,hcap⟩ := tc_column_cap hq hL hj hm hl
  obtain ⟨K,_,hK⟩ := tcCell_integrand_estimate p hL hρ hR hD F
  have hV' : 0 < ∏ k, V k := Finset.prod_pos fun k _ => hV k
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  have hb : 6 ≤ collisionPower p := by
    have h₁ := (two_six_power hp).1
    have h₂ := collisionPower_eq hp
    omega
  refine ⟨fun y => K * cellDensity δ (collisionPower p) V y / ((∏ k, V k) * twoSixGaussian),
    ((cellDensity_integrable hδ _ hV).const_mul _).div_const _,?_⟩
  filter_upwards [hc,hcap,hr.eventually (eventually_gt_atTop 0)] with i hi hFi hri y hy
  have hi' : 0 < (paperRank q L j (m i) : ℝ) := Nat.cast_pos.mpr hri
  have hcap' (k : ℕ) : (f i k:ℝ) / (paperRank q L j (m i):ℝ)^2 ≤ F := by
    by_cases hk : k = 0
    · rw [hk,((mem_columns _ _).mp (hf i)).1,Nat.cast_zero,zero_div]
      exact hF
    exact (div_le_iff₀ (pow_pos hi' 2)).mpr (hFi k (Nat.pos_of_ne_zero hk))
  have hest := hK hi he hri hcap' hy
  have hscale : 0 < h.scale i := leadingScale_pos hri _ _ _
  unfold rescaled
  dsimp only
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact cell_scale_ineq hi' hV' twoSixGaussian_pos (Real.exp_pos _) hb hest

theorem cell_collision_bound (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hf : ∀ i, f i ∈ columns (m i))
    (hl : ProfileLimit (stretch Limit.alpha) x m f)
    (hc : h.RegularContours t s ρ R D δ) (hρ : ρ < 1) (hR : 0 < R)
    (hD : 0 < D) (hδ : 0 < δ) (he : TCSeparated t s ε)
    (hp : p ∈ twoSixAssignments) (hV : ∀ k, 0 < V k) :
    h.CellBound t s ε p V ∧ (¬twoSixBalanced p → h.CellLimit t s p V 0) := by
  obtain ⟨B,hB,hb⟩ := h.rescaled_collision_power hq hL hj hm hf hl hc hρ hR hD hδ he hp hV
  have hr : Tendsto (fun i => (paperRank q L j (m i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop)
  constructor
  · refine ⟨B,hB,?_⟩
    filter_upwards [hb,hr.eventually (eventually_ge_atTop 1)] with i hi hri y hy
    exact (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hri)).trans (hi y hy)
  intro hn y
  have hpow : 1 ≤ collisionPower p - 6 := by
    have h₁ := (two_six_power hp).1
    have h₂ := collisionPower_eq hp
    have h₃ := mt (two_six_power hp).2.mp hn
    omega
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hr.const_div_atTop (B y))
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [hb,hr.eventually (eventually_ge_atTop 1),tcLocalBox_eventually he.pos V hr y]
    with i hi hri hy
  apply (le_div_iff₀ (zero_lt_one.trans_le hri)).mpr
  exact (mul_le_mul_of_nonneg_left ((pow_one _).symm.trans_le (pow_le_pow_right₀ hri hpow))
    (norm_nonneg _)).trans (hi y hy)

end MovingSignData
end Hopkins
