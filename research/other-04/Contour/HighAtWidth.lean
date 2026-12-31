import Contour.TopWidth
import Contour.HighBoth

/-! Reprice every ordered top factor incident to a deletion using the
actual moment width in radians. Retain the far-point bonus for the
selected pivot. Frames carry the geometric movement and depth bounds. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments Outlier Bands

variable {a : Sample} {f : ℕ → ℕ} {r : ℕ} {R : ℝ}

def scaledPairs {k : ℕ} (τ : ℝ) (X s v : Fin k → ℝ) (I : Finset (Fin k)) :=
  ∏ i, ∏ j, if i ≠ j ∧ (i ∉ I ∨ j ∉ I)
    then ‖1 - node X s v i / node X s v j‖ / τ else 1

theorem reprice_pairs {k M : ℕ} (X s v : Fin k → ℝ) (I : Finset (Fin k))
    {τ : ℝ} (hτ : 0 < τ) (hp : 0 < radius M 1) (hu : radius M 1 ≤ 1024*τ) :
    scaledPairs τ X s v I ≤
      exp (2048 * (Iᶜ.card:ℝ) * k) * touched M X s v I := by
  let q := fun i : Fin k => if i ∈ Iᶜ then (1024:ℝ) else 0
  have qn (i : Fin k) : 0 ≤ q i := by unfold q; split <;> norm_num
  have qs : ∑ i, q i = (Iᶜ.card:ℝ)*1024 := by
    unfold q
    have eq : (univ.filter (fun i : Fin k => i ∈ Iᶜ)) = Iᶜ := by ext; simp
    rw [← Finset.sum_filter,eq]
    simp
  have tot : (∑ i, ∑ j, (q i + q j)) = 2048 * (Iᶜ.card:ℝ)*k := by
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,qs]
    ring
  rw [← tot,Real.exp_sum,scaledPairs,touched,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by split <;> positivity)
  intro i _
  rw [Real.exp_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => by split <;> positivity)
  intro j _
  split
  · next h =>
    have t : 1024 ≤ q i + q j := by
      rcases h.2 with hi|hj
      · simpa only [q,if_pos (mem_compl.mpr hi)] using
          (le_add_of_nonneg_right (a:=(1024:ℝ)) (qn j))
      · simpa only [q,if_pos (mem_compl.mpr hj)] using
          (le_add_of_nonneg_left (a:=(1024:ℝ)) (qn i))
    have hb : radius M 1 ≤ exp (q i + q j)*τ :=
      hu.trans (mul_le_mul_of_nonneg_right
        ((show 1024 ≤ q i + q j + 1 by linarith only [t]).trans (Real.add_one_le_exp _)) hτ.le)
    rw [← mul_div_assoc,div_le_div_iff₀ hτ hp]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring)
  · rw [mul_one]
    exact Real.one_le_exp (add_nonneg (qn i) (qn j))

theorem radius_to_topTau (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f) :
    radius a.M 1 ≤ 1024 * topTau a f := by
  have u := (topFactor_bounds hf reg).1
  have b : 1 ≤ π := by
    have a0 := Saddle.alpha_bounds.1
    rw [Saddle.alpha,le_div_iff₀ (by positivity)] at a0
    have t : 1 ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [a0,t]
  have q : topTurns a f ≤ topTau a f := by
    rw [topTurns]
    exact div_le_self (by unfold topTau; positivity) (by linarith only [b])
  have h := topTurns_radius hf reg 1
  rw [mul_one,mul_one] at h
  have p : radius a.M (topFactor a f) = topFactor a f * radius a.M 1 := by
    unfold radius
    ring
  have pos : 0 ≤ radius a.M 1 := by unfold radius; positivity
  linarith only [h,q,p,mul_le_mul_of_nonneg_right u pos]

theorem high_loss_coefficient {H R : ℝ} (hR : 10^15 ≤ R) (lo : R/1024 ≤ H) :
    2048 - H^2 / 10737418240 + H ≤ -R^2 / 45035996273704960 := by
  have big : 10^11 ≤ H := by linarith only [hR,lo]
  have h : (R/1024)^2 ≤ H^2 := pow_le_pow_left₀ (by linarith only [hR]) lo 2
  have q : 10^11 * H ≤ H^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right big (by linarith only [big])
  linarith only [q,h,big]

theorem top_factor_window {R : ℝ} (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ (a : Sample) (f : ℕ → ℕ), m ≤ a.M → Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      R/1024 ≤ topFactor a f * R ∧ topFactor a f * R ≤ Saddle.T a.M := by
  obtain ⟨m,hm⟩ := exists_nat_gt (exp (512*R))
  refine ⟨m,?_⟩
  intro a f h hf reg
  have mp : 0 < (rt a.M) := rt_pos (by have := big_M a.S;omega)
  have x : 512*R ≤ Saddle.T a.M := (Real.le_log_iff_exp_le mp).mpr
    (hm.le.trans (rt_le h))
  obtain ⟨hl,hu⟩ := topFactor_bounds hf reg
  have pr : 0 ≤ R := by linarith only [hR]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hl pr],(mul_le_mul_of_nonneg_right hu pr).trans x⟩

end Contour.Torus.Iterated.Fitted.Outside

