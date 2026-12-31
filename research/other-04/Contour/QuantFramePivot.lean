import Contour.QuantFrameHigh

/-! The wide chart selects a centre by minimising with its fitted cap.
Compare the resulting energy with the standard capped score for every
centre. Only one of the two comparisons loses a factor, depending on
which cap is larger. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Real Finset UnitAddTorus
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


namespace ChartCap

private def sqrCap (q d : ℝ) := (min 1 (q*d))^2

private theorem cap_le {q r L d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hL : 1 ≤ L)
    (bound : q ≤ L*r) : sqrCap q d ≤ L^2 * sqrCap r d := by
  unfold sqrCap
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rcases le_total 1 (r*d) with h|h
  · rw [min_eq_left h,mul_one]
    exact (min_le_left _ _).trans hL
  · rw [min_eq_right h,← mul_assoc]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right bound hd)

private theorem cap_cost {n : ℕ} {τ ρ : ℝ} (hp : 0 < ρ) (x : T n) (i j : Fin n) :
    sqrCap (2*π*ρ/τ) (dist (x i) (x j)) = ρ^2 * Stage.Pivot.cost τ ρ x i j := by
  rw [sqrCap,Stage.Pivot.cost,← mul_pow]
  congr 1
  have h : (2*π*ρ/τ) * dist (x i) (x j) = ρ*(2*π*dist (x i) (x j)/τ) := by ring
  rw [h]
  generalize 2*π*dist (x i) (x j)/τ = z
  rcases le_total z ρ⁻¹ with e|e
  · have c := mul_le_mul_of_nonneg_left e hp.le
    rw [mul_inv_cancel₀ hp.ne'] at c
    rw [min_eq_right c,min_eq_left e]
  · have c := mul_le_mul_of_nonneg_left e hp.le
    rw [mul_inv_cancel₀ hp.ne'] at c
    rw [min_eq_left c,min_eq_right e,mul_inv_cancel₀ hp.ne']

private theorem wide_sum {n m : ℕ} (e : n = m) (x : T n) (hi : 0 < n) {τ ρ : ℝ}
    (hp : 0 < ρ) (X : Fin m → ℝ)
    (hx : ∀ i, X i = rel (x (Fin.cast e.symm i) - Stage.Pivot.wide hi τ ρ x))
    (j : Fin m) :
    ∑ i, sqrCap (2*π*ρ/τ) |X i| ≤ ∑ i, sqrCap (2*π*ρ/τ) |pivotOffsets X j i| := by
  cases e
  let b := Stage.Pivot.index hi (Stage.Pivot.energy τ ρ) x
  have e₁ (i : Fin n) : |X i| = dist (x i) (x b) := by
    rw [hx,abs_rel,dist_eq_norm]
    rfl
  have e₂ (i : Fin n) : |pivotOffsets X j i| = dist (x i) (x j) := by
    rw [pivotOffsets,abs_rel,AddCircle.coe_sub,hx,hx,cast_rel,cast_rel,sub_sub_sub_cancel_right,dist_eq_norm]
    rfl
  simp_rw [e₁,e₂,cap_cost hp,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((Stage.Pivot.index_spec hi (Stage.Pivot.energy τ ρ) x).1 j)
    (sq_nonneg _)

private theorem cap_count {n M : ℕ} (mp : 0 < (rt M)) (X : Fin n → ℝ) (I : Finset (Fin n)) :
    ((farSet M X I).card : ℝ) ≤ ∑ i, sqrCap (rt M) |X i| := by
  calc
    _ = ∑ _i ∈ farSet M X I, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ farSet M X I, sqrCap (rt M) |X i| := by
      apply sum_le_sum
      intro i hi
      have k := (div_le_iff₀ mp).mp (mem_filter.mp hi).2
      rw [sqrCap,min_eq_left (by rw [mul_comm];exact k),one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)

private theorem cap_est {n M : ℕ} (mp : 0 < (rt M)) (X : Fin n → ℝ) (I : Finset (Fin n))
    (j : Fin n) {q L K : ℝ} (qp : 0 ≤ q)
    (best : ∑ i, sqrCap q |X i| ≤ ∑ i, sqrCap q |pivotOffsets X j i|)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (lo : (rt M) ≤ L*q) (hi : q ≤ K*rt M) :
    ((farSet M X I).card : ℝ) ≤ (L*K)^2 * pivotScore M X j := by
  refine (cap_count mp X I).trans ?_
  rw [mul_pow,mul_assoc]
  have a₁ := sum_le_sum (s:=univ) fun i _ => cap_le mp.le (abs_nonneg (X i)) hL lo
  have a₂ := sum_le_sum (s:=univ) fun i _ => cap_le qp (abs_nonneg (pivotOffsets X j i)) hK hi
  rw [← Finset.mul_sum] at a₁ a₂
  exact a₁.trans (mul_le_mul_of_nonneg_left (best.trans a₂) (sq_nonneg _))

theorem wide_count (w : Widths a f R) (U : Fields a R) (x : Circles a)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (n : x (first a) ∉ (w.geom U).D.narrow) :
    let g := w.geom U
    ∀ j, ((farSet a.M (g.frameX x) (g.frameI x)).card:ℝ)/(1048576*(col:ℝ)^2) ≤
       pivotScore a.M (g.frameX x) j := by
  intro g j
  have ht := topMoment_pos hf reg
  have hn : 0 < N a := by unfold N Saddle.startBlock; positivity
  have hm : 0 < (rt a.M) := rt_pos (by have := big_M a.S;omega)
  have hp : 0 < g.D.ρ := by change 0 < (N a:ℝ)/√(rt a.M); positivity
  have hτ : 0 < g.D.τ := by change 0 < topTau a f; unfold topTau; positivity
  let q := 2*π*g.D.ρ/g.D.τ
  have hq : 0 < q := by unfold q; positivity
  have c1 := col_one
  have cp : (0:ℝ) < col := by linarith only [c1]
  have eq : q * (col * topFactor a f) = rt a.M := by
    change (2*π*((N a:ℝ)/√(rt a.M))/topTau a f)*(col * topFactor a f) = _
    unfold topTau topFactor
    field_simp
    ring
  have best := wide_sum (dim_top a) (x (first a)) g.D.hi (τ:=g.D.τ) hp (g.frameX x)
    (fun i => by rw [Geometry.frameX,Input.relative,g.D.centre_wide n]) j
  obtain ⟨hl,hu⟩ := topFactor_bounds hf reg
  have tf : 0 < topFactor a f := lt_of_lt_of_le (by norm_num) hl
  have lo := mul_le_mul_of_nonneg_left
    (hl.trans (le_mul_of_one_le_left tf.le c1)) hq.le
  have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu cp.le) hq.le
  have hi' : q*(col*512) ≤ 1024*col*q := by linarith only [mul_pos hq cp]
  have c2 : 1 ≤ 1024*(col:ℝ) := by linarith only [c1]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 1048576*(col:ℝ)^2)).mpr
  rw [mul_comm]
  rcases le_total q (rt a.M) with e|e
  · rw [show 1048576*(col:ℝ)^2 = (1024*col*1)^2 by ring]
    exact cap_est hm _ _ j hq.le best c2 le_rfl (eq.symm.le.trans (hi.trans hi')) (by simpa)
  · rw [show 1048576*(col:ℝ)^2 = (1*(1024*col))^2 by ring]
    exact cap_est hm _ _ j hq.le best le_rfl c2 (by simpa)
      (by linarith only [eq,lo,mul_le_mul_of_nonneg_right c1 hm.le])

end ChartCap
end Contour.Torus.Iterated.Fitted.Outside
