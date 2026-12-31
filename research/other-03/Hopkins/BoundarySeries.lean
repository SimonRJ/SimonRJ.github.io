import Hopkins.BlockLimit
import Hopkins.BlockMesh
import Hopkins.BlockConcentration

/-! Continuity on the closed disk for the exponential model. -/
namespace Hopkins
open MeasureTheory Filter Topology Set Metric

theorem model_block_control [Palette] : ∀ᵐ ω ∂model, BlockControl ω := by
  let bad (j : ℕ) (z : ℂ) :=
    {ω | 1 / ((2^j : ℕ) : ℝ) < ‖randomBlock ω (2^j) z‖}
  let B (j : ℕ) := ⋃ z ∈ blockMesh (2^j), bad j z
  let D := 4 * (256:ℝ)^6 * Nat.factorial 6
  have hB (j : ℕ) : model.real (B j) ≤ D / (2:ℝ)^j := by
    let m : ℕ := 2^j
    have hm : 0 < m := by unfold m; positivity
    have hd := block_exp_bound (Nat.one_le_cast.mpr hm : (1:ℝ) ≤ m)
    calc
      _ ≤ ∑ z ∈ blockMesh m, model.real (bad j z) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ blockMesh m, 4 * Real.exp (-((m:ℝ)^2/256)) :=
        Finset.sum_le_sum fun _ hz => randomBlock_tail hm (blockMesh_norm hz).le
      _ ≤ (m:ℝ)^10 * (4 * Real.exp (-((m:ℝ)^2/256))) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast blockMesh_card m
      _ ≤ _ := by simpa only [m,Nat.cast_pow,Nat.cast_ofNat] using hd
  have hsum : Summable (fun j => model.real (B j)) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hB ?_
    simpa only [div_eq_mul_inv,one_mul,inv_pow] using summable_geometric_two.mul_left D
  have hne := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum
  have he (j : ℕ) : ENNReal.ofReal (model.real (B j)) = model (B j) := ofReal_measureReal
  simp_rw [he] at hne
  have hfin : (∑' j, model (B j)) ≠ ⊤ := hne ▸ ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_not_mem hfin,ae_boundedX] with ω hω hx
  have ht := Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)
  unfold BlockControl
  filter_upwards [hω,ht.eventually (blockMesh_control hx)] with j hj hc
  have wall : ∀ z ∈ blockMesh (2^j), ‖randomBlock ω (2^j) z‖ ≤ 1 / ((2^j:ℕ):ℝ) :=
    fun z hz => le_of_not_gt fun hb => hj (Set.mem_iUnion₂.mpr ⟨z,hz,hb⟩)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc wall

theorem model_boundary_continuous [Palette] :
    ∀ᵐ ω ∂model, ContinuousOn (boundarySeries ω) (closedBall 0 1) ∧
      ∀ z, ‖z‖ < 1 → boundarySeries ω z = limitPhase (exponentialX ω) 1 z := by
  filter_upwards [model_block_control,ae_boundedX] with ω hb hx
  exact ⟨boundary_continuous hb, fun _ hz => boundary_inside hx hb hz⟩

end Hopkins
