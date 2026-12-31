import Hopkins.BoxReduction
import Hopkins.AngularMesh
import Hopkins.FlatInterpolation
import Hopkins.LagrangeSmall
import Hopkins.FromBoundary

/-!
# Oscillation on every path, for the concrete exponential product law

The probability-one mesh event is chosen before the paths or their
starting points. Boundedness on the closed disk and the deterministic
interpolation bound then apply to every real constant on that event.
-/
namespace Hopkins
open Set Metric Filter Topology MeasureTheory

private theorem bounded_differences {g h : ℂ → ℂ}
    (hc : ContinuousOn h (closedBall 0 1)) (he : ∀ z, ‖z‖ < 1 → h z = g z) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ ball (0:ℂ) 1, ∀ y ∈ ball (0:ℂ) 1, ‖g x - g y‖ ≤ K := by
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ hc.norm
  refine ⟨‖h w‖ + ‖h w‖ + 1,by positivity,?_⟩
  intro x hx y hy
  rw [← he x (mem_ball_zero_iff.mp hx),← he y (mem_ball_zero_iff.mp hy)]
  exact (norm_sub_le _ _).trans ((add_le_add (hw (ball_subset_closedBall hx))
    (hw (ball_subset_closedBall hy))).trans (le_add_of_nonneg_right zero_le_one))

theorem path_oscillation [Palette] : PathOscillation := by
  obtain ⟨B,hB,hbox⟩ := point_box
  unfold PathOscillation
  filter_upwards [angular_mesh hB hbox,model_boundary_continuous,model_ae_phase_analytic]
    with ω hm hc ha
  obtain ⟨K,hK,hbd⟩ := bounded_differences hc.1 hc.2
  intro C hC
  obtain ⟨j,hj,hmesh,herr⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and (hm.and (lagrange_small hK hC))).exists
  let M := (2:ℕ)^j
  have hM : 2 ≤ M := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j from hj))
  have hm₂ : (2:ℝ) ≤ M := by exact_mod_cast hM
  let δ := 1/(M:ℝ)^20
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < 1/128 := one_div_lt_one_div_of_lt (by norm_num)
    ((by norm_num : (128:ℝ) < 2^20).trans_le (pow_le_pow_left₀ (by norm_num) hm₂ 20))
  refine ⟨δ,⟨hδ,hδ'⟩,?_⟩
  intro p a b hab hp hz he _
  by_contra! hf
  have hz' : ‖p a‖ = 1-2/(M:ℝ)^20 := by rw [hz]; unfold δ; ring
  obtain ⟨ζ,hζ,hclose,hgood⟩ := hmesh (p a) hz'
  let g := limitPhase (exponentialX ω) 1
  have hnear (x : ℂ) (hx : ‖x-p a‖ ≤ δ/4096) :
      ‖g x - g (p a)‖ ≤ (1/(M:ℝ)^12)/2 := by
    apply (flat_interpolation (ha 1) hK hbd hδ hC (by omega : 0 < 2*j) hab hp hz he hf x hx).trans
    simpa only [δ,M,Nat.cast_pow,Nat.cast_ofNat] using herr
  apply hgood
  intro i
  have h₁ := hnear (freqBase M ζ) (hclose.trans (by change δ/16384 ≤ δ/4096; linarith))
  have h₂ := hnear (freqNode M ζ i) (by
    have hd := freqNode_dist hM hζ i
    apply (norm_sub_le_norm_sub_add_norm_sub _ (freqBase M ζ) _).trans
    change ‖freqNode M ζ i - freqBase M ζ‖ ≤ δ/16384 at hd
    change ‖freqBase M ζ - p a‖ ≤ δ/16384 at hclose
    linarith only [hd,hclose,hδ])
  apply (Complex.abs_re_le_norm _).trans
  change ‖g (freqNode M ζ i) - g (freqBase M ζ)‖ ≤ _
  rw [norm_sub_rev] at h₁
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g (p a)) _).trans
    ((add_le_add h₂ h₁).trans_eq (add_halves _))

end Hopkins
