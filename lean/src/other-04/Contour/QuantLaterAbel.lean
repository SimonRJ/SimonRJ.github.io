import Contour.FittedPowers
import Contour.SliceScale

/-! A second moment with exponential damping for the actual fitted
powers. Prefix majorisation absorbs the small scales in one initial
atom. This avoids using the pointwise frequency cap and losing a log. -/
noncomputable section
variable [Contour.Tilt.Setup]
open Finset Real
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Moments WindowLaw

namespace LaterAbel
variable {a : Sample} {f : ℕ → ℕ}

theorem short_prefix (a : Sample) (i : Fin a.tail.length) :
    (2:ℝ)^(index a.u) ≤ 1/laterDepth a i := by
  have hm : 0 < (rt a.M) := by
    exact rt_pos (by have := big_M a.S; omega)
  have q : (2:ℝ)^(index a.u) ≤ (rt a.M)^((1:ℝ)/3) := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hm.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,
      Real.rpow_one,← pow_mul]
    have ix := a.S.big
    refine le_trans ?_ (rt_low a.M)
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : index a.u * 3 ≤ 8*index a.u-3)).trans (size_bracket a.S).1
  refine q.trans ?_
  have le := one_div_le_one_div_of_le (later_pos a i) (laterDepth_scale a i).2
  simpa only [one_div, inv_inv] using le

def avg (H M : ℝ) (i : ℕ) := 10*M + if i = 0 then 10*M*H else 0

theorem prefix_upper (reg : Sweep.Regular (index a.u) a.M f)
    (j : ℕ) (hj : j ≤ cutoff (index a.u)) :
    (∑ k ∈ range j, ((k:ℝ)+1) * f (k+1)) ≤
      ∑ k ∈ range j, avg ((2:ℝ)^(index a.u)) (rt a.M) k := by
  by_cases h : j = 0
  · simp [h]
  let H := 2^(index a.u)
  have hc : H ≤ cutoff (index a.u) := by
    have y : H ≤ scale (index a.u) := (Nat.pow_le_pow_right (by decide)
      (by omega : index a.u ≤ 8*index a.u)).trans (scale_low _)
    exact y.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 82+48*index a.u))
  have z := Moments.low_mass a.S.big reg.estimates (le_max_right j H)
    ((max_le hj hc).trans (range_cut a.S.big).2)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left j H))
    (fun k _ _ => by positivity)).trans ?_
  rw [← Tilt.weight_eq]
  have u : 2*(scale (index a.u):ℝ) ≤ 10*rt a.M := by linarith only [a.S.rt_lower]
  have v : (OPAC038.weight (max j H) f:ℝ) ≤ 10*rt a.M*((j:ℝ)+H) := by
    have y : (OPAC038.weight (max j H) f:ℝ) ≤ 2*(scale (index a.u):ℝ)*((max j H:ℕ):ℝ) := by
      exact_mod_cast z
    refine y.trans (mul_le_mul u ?_ (Nat.cast_nonneg _) (by positivity))
    exact_mod_cast (show max j H ≤ j+H from max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have w : 0 ∈ range j := mem_range.mpr (by omega)
  simp only [avg, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_ite_eq', w, if_true]
  refine v.trans_eq ?_
  unfold H
  push_cast
  ring

theorem first (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length) :
    ∑ k ∈ range (cutoff (index a.u)),
      exp (-(laterDepth a i / 4 * ((k:ℝ)+1))) * (((k:ℝ)+1) * f (k+1)) ≤
      50 * rt a.M / laterDepth a i := by
  let d := laterDepth a i
  let H := (2:ℝ)^(index a.u)
  let n := cutoff (index a.u)
  let w := fun k : ℕ => exp (-(d/4 * ((k:ℝ)+1)))
  have hd : 0 < d := later_pos a i
  have mon (j : ℕ) : w (j+1) ≤ w j := by
    unfold w
    rw [exp_le_exp, neg_le_neg_iff, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  apply (Comparison.abel _ _ w (fun _ => (exp_pos _).le) mon (prefix_upper reg)).trans
  have hp : 0 ∈ range n := mem_range.mpr (range_cut a.S.big).1
  have u : ∑ k ∈ range n, w k ≤ 1/(d/4) := scaled_geometric (by positivity) _
  have v : w 0 ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  change (∑ k ∈ range n, w k * avg H (rt a.M) k) ≤ 50*rt a.M/d
  simp only [avg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mul_ite,mul_zero,
    sum_ite_eq',hp,if_true]
  have t : 0 ≤ H := by unfold H; positivity
  have m : H ≤ 1/d := short_prefix a i
  have b := mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ 10*rt a.M*H)
  rw [one_mul] at b
  refine (add_le_add (mul_le_mul_of_nonneg_right u (by positivity))
    (b.trans (mul_le_mul_of_nonneg_left m (by positivity)))).trans_eq ?_
  ring

theorem quad_exp {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    x^2 * exp (-x*d/2) ≤ 4/d * (exp (-(d/4*x))*x) := by
  have t : x*d/4 ≤ exp (x*d/4) := by linarith only [Real.add_one_le_exp (x*d/4)]
  calc
    _ = 4/d * ((x*d/4 * exp (-x*d/2))*x) := by field_simp; ring
    _ ≤ 4/d * ((exp (x*d/4) * exp (-x*d/2))*x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right t (exp_pos _).le) hx) (by positivity)
    _ = _ := by rw [← Real.exp_add,show x*d/4 + -x*d/2 = -(d/4*x) by ring]

theorem second (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length) :
    let s := fittedSource a f
    ∑ k, (s.multiplicity k : ℝ) * ((s.frequency k:ℝ)^2 *
        exp (-(s.frequency k:ℝ)*laterDepth a i/2)) ≤
      200 * rt a.M / (laterDepth a i)^2 := by
  let d := laterDepth a i
  let n := cutoff (index a.u)
  let v := fun k : ℕ => (Sweep.cycles f k:ℝ) * ((k:ℝ)^2 * exp (-(k:ℝ)*d/2))
  have hd : 0 < d := later_pos a i
  apply (sum_attach (powers a f) v).trans_le
  have sub : powers a f ⊆ Ico 1 (n+1) := by
    intro k hk
    have h := mem_Icc.mp (mem_filter.mp hk).1
    exact mem_Ico.mpr ⟨h.1,Nat.lt_succ_of_le h.2⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => by unfold v; positivity)).trans
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have u := mul_le_mul_of_nonneg_left (first reg i) (by positivity : 0 ≤ 4/d)
  refine le_trans ?_ (u.trans_eq ?_)
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro k _
    have vc : (Sweep.cycles f (k+1):ℝ) ≤ f (k+1) := by
      exact_mod_cast (show Sweep.cycles f (k+1) ≤ f (k+1) by
        unfold Sweep.cycles; split <;> omega)
    unfold v
    rw [add_comm 1 k,Nat.cast_succ]
    refine (mul_le_mul vc (quad_exp (by positivity) hd) (by positivity)
      (Nat.cast_nonneg _)).trans_eq ?_
    dsimp only [d]
    ring
  · dsimp only [d]
    ring

end LaterAbel
end Contour.Torus.Iterated.Fitted.Outside

