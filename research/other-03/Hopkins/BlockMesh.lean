import Hopkins.RandomBlock
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Controlling a random polynomial on the closed disk by a finite mesh

For block indices in [m⁴,(2m)⁴), bounded normalized coordinates give
a Lipschitz estimate of order m⁸ on the circle. A mesh of at most m¹⁰
nodes therefore costs at most 1/m for large m. The maximum modulus
principle extends the boundary estimate to the entire closed disk.
-/
noncomputable section
namespace Hopkins
open Filter Topology Real

def meshNode (m i : ℕ) : ℂ :=
  Complex.exp (((π - 2 * π * i / (m:ℝ)^10 : ℝ) : ℂ) * Complex.I)

def blockMesh (m : ℕ) : Finset ℂ := by
  classical
  exact (Finset.range (m^10)).image (meshNode m)

theorem blockMesh_card (m : ℕ) : (blockMesh m).card ≤ m^10 := by
  classical
  exact (Finset.card_image_le).trans (Finset.card_range _).le

theorem blockMesh_norm {m : ℕ} {z : ℂ} (hz : z ∈ blockMesh m) : ‖z‖ = 1 := by
  classical
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact Complex.norm_exp_ofReal_mul_I _

theorem blockMesh_approx {m : ℕ} (hm : 2 * π ≤ (m:ℝ)^10) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ w ∈ blockMesh m, ‖z - w‖ ≤ 4 * π / (m:ℝ)^10 := by
  classical
  let N := (m:ℝ)^10
  have hπ : 0 < 2 * π := by positivity
  have hp : 0 < N := hπ.trans_le hm
  let x := (π - z.arg) * N / (2*π)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (sub_nonneg.mpr
    (Complex.arg_le_pi z)) hp.le) hπ.le
  have hx' : x < N := by
    rw [show x = _ from rfl,div_lt_iff₀ hπ,mul_comm (π - z.arg)]
    exact mul_lt_mul_of_pos_left (by linarith [Complex.neg_pi_lt_arg z]) hp
  let i := ⌊x⌋₊
  have hi : i < m^10 := (Nat.floor_lt hx).mpr (by simpa [N] using hx')
  let θ := π - 2 * π * i / N
  have hlo : 0 ≤ θ - z.arg := by
    have h := (le_div_iff₀ hπ).mp (Nat.floor_le hx)
    unfold θ
    rw [sub_right_comm,sub_nonneg,div_le_iff₀ hp,mul_comm (2 * π)]
    exact h
  have hhi : θ - z.arg ≤ 2*π/N := by
    have h := (div_lt_iff₀ hπ).mp (Nat.lt_floor_add_one x)
    unfold θ
    rw [sub_right_comm,sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
    change (π - z.arg) * N ≤ 2 * π + 2 * π * (⌊x⌋₊:ℝ)
    linarith
  have hnode : meshNode m i = Complex.exp (((θ-z.arg:ℝ):ℂ) * Complex.I) * z := by
    have hu := Complex.norm_mul_exp_arg_mul_I z
    rw [hz,Complex.ofReal_one,one_mul] at hu
    conv_rhs => arg 2; rw [← hu]
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,sub_add_cancel]
    rfl
  refine ⟨meshNode m i,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,?_⟩
  have hn : ‖(((θ-z.arg:ℝ):ℂ) * Complex.I)‖ = θ - z.arg := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hlo,Complex.norm_I,mul_one]
  have hsmall := hhi.trans ((div_le_one hp).mpr hm)
  have hb := Complex.norm_exp_sub_one_le (hn.trans_le hsmall)
  rw [norm_sub_rev,hnode,← sub_one_mul,norm_mul,hz,mul_one]
  rw [hn] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold N;ring))

private theorem unit_power_lip {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ (k:ℝ) * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z^(k+1) - w^(k+1) = (z^k - w^k) * z + w^k * (z - w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,hz,hw,one_pow,mul_one,one_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_right ih _

theorem block_lipschitz [Palette] {ω : ℕ → ℝ} {C : ℝ} (h : ∀ k : ℕ, ‖exponentialX ω k / k‖ ≤ C)
    (m : ℕ) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖randomBlock ω m z - randomBlock ω m w‖ ≤ 256 * (|C| + 1) * (m:ℝ)^8 * ‖z-w‖ := by
  let N := (2*m)^4
  have hcoeff (k : ℕ) : ‖limitCoeff (exponentialX ω) 1 k‖ ≤ |C| + 1 := by
    by_cases hk : k = 0
    · simp [limitCoeff,hk]; positivity
    rw [limitCoeff,if_neg hk,div_one,sub_div]
    apply (norm_sub_le _ _).trans
    apply add_le_add ((h k).trans (le_abs_self _))
    rw [Real.norm_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le zero_lt_one
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk) : 1 ≤ (k:ℝ))).trans (by simp)
  unfold randomBlock
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ((Finset.Ico (m^4) N).card:ℝ) * ((|C|+1) * (N * ‖z-w‖)))
  · rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro k hk
    have hk' : (k:ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).2.le
    rw [← mul_sub,norm_mul,Complex.norm_real]
    exact mul_le_mul (hcoeff k) ((unit_power_lip hz hw k).trans
      (mul_le_mul_of_nonneg_right hk' (norm_nonneg _))) (norm_nonneg _) (by positivity)
  · rw [Nat.card_Ico]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N (m^4)))
      (by positivity : 0 ≤ (|C|+1) * (N * ‖z-w‖))).trans_eq ?_
    unfold N
    push_cast
    ring

theorem blockMesh_control [Palette] {ω : ℕ → ℝ} (h : BoundedX ω) :
    ∀ᶠ m : ℕ in atTop, (∀ z ∈ blockMesh m, ‖randomBlock ω m z‖ ≤ 1/(m:ℝ)) →
      ∀ z ∈ Metric.closedBall (0:ℂ) 1, ‖randomBlock ω m z‖ ≤ 2/(m:ℝ) := by
  obtain ⟨C,hC⟩ := h
  have hmesh : ∀ᶠ m : ℕ in atTop, 2 * π ≤ (m:ℝ)^10 :=
    ((tendsto_pow_atTop (by decide : (10:ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hl : ∀ᶠ m : ℕ in atTop, (256 * (|C| + 1) * (4 * π)) ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hmesh,hl,eventually_gt_atTop 0] with m hm hl' hp hq z hz
  have hd : Differentiable ℂ (randomBlock ω m) := by
    unfold randomBlock
    exact Differentiable.sum fun k _ => (differentiable_id.pow k).const_mul _
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall
    hd.diffContOnCl ?_ (subset_closure hz)
  intro w hw
  have hw' := mem_sphere_zero_iff_norm.mp (Metric.frontier_closedBall_subset_sphere hw)
  obtain ⟨u,hu,ha⟩ := blockMesh_approx hm hw'
  have hdiff := (block_lipschitz hC m hw' (blockMesh_norm hu)).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))
  have hp' : 0 < (m:ℝ) := Nat.cast_pos.mpr hp
  have hb : 256 * (|C|+1) * (m:ℝ)^8 * (4*π / (m:ℝ)^10) ≤ 1/(m:ℝ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos hp' _) hp']
    convert mul_le_mul_of_nonneg_right hl' (pow_pos hp' 9).le using 1 <;> ring
  have he := (norm_sub_norm_le (randomBlock ω m w) (randomBlock ω m u)).trans
    (hdiff.trans hb)
  have hu' := hq u hu
  refine (sub_le_iff_le_add.mp he).trans ?_
  rw [show (2:ℝ) = 1 + 1 by norm_num, add_div]
  exact add_le_add le_rfl hu'

end Hopkins
