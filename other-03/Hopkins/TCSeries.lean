import Hopkins.TCScalar
import Hopkins.TCPhase
import Hopkins.TCCross
import Hopkins.TCRatio
import Hopkins.RescaledTail

/-!
# One bound for the trace correction on an entire polydisk

There is no cutoff in the trace frequency. A comparison between the
total squared deviation and each active trace pays for the denominator
using a slightly larger geometric weight.
-/
noncomputable section
namespace Hopkins
open Finset

def tcVariance {d : ℕ} (y : Fin d → ℂˣ) := ∑ i, ‖(y i:ℂ)-1‖^2

theorem tcVariance_nonneg {d : ℕ} (y : Fin d → ℂˣ) : 0 ≤ tcVariance y :=
  sum_nonneg fun _ _ => sq_nonneg _

def tcPrincipal (f : ℕ → ℕ) (r : ℝ) (w : Fin 8 → ℂˣ) : ℂ :=
  (∑ i, (r:ℂ)*columnPhase f r (w i)) + columnCoupling f r (fun i => (w i:ℂ))

def tcMain (f : ℕ → ℕ) (r : ℝ) (w : Fin 8 → ℂˣ) : ℂ :=
  Complex.exp (tcPrincipal f r w)

def tcGeometric (t : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, ((k+1:ℕ):ℝ)^m * t^(k+1)

theorem tcGeometric_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ tcGeometric t m :=
  tsum_nonneg fun _ => by positivity

private theorem tc_sum_le {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (n m : ℕ) :
    ∑ k ∈ range n, ((k+1:ℕ):ℝ)^m * t^(k+1) ≤ tcGeometric t m := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m (show ‖t‖ < 1 by
    rwa [Real.norm_of_nonneg ht])
  exact ((summable_nat_add_iff 1).mpr h).sum_le_tsum _ (fun _ _ => by positivity)

def tcCost (a b F : ℝ) :=
  8192*F*tcGeometric (a*b^2) 0 + 32*F*tcGeometric (a*b^2) 2 + tcCrossConst a b

theorem tcCost_nonneg {a b F : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hF : 0 ≤ F) :
    0 ≤ tcCost a b F := by
  have h : 0 ≤ a*b^2 := by positivity
  unfold tcCost
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (tcGeometric_nonneg h _))
    (mul_nonneg (by positivity) (tcGeometric_nonneg h _))) (tcCrossConst_nonneg ha hb)

variable {a b F : ℝ} {d n : ℕ} {y : Fin d → ℂˣ} {w : Fin 8 → ℂˣ} {f : ℕ → ℕ}

theorem tc_tail_trace (hw : ∀ v, ‖(w v:ℂ)‖ ≤ a) (k : ℕ) :
    ‖tracePower w k‖ ≤ 8 * a^k := by
  unfold tracePower
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum (s := univ) (fun i _ =>
    show ‖(w i:ℂ)^k‖ ≤ a^k by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hw i) k))

def tcTaylor (f : ℕ → ℕ) (r : ℝ) (w : Fin 8 → ℂˣ) (k : ℕ) : ℂ :=
  (f k:ℂ) * (tracePower w k/(r:ℂ) - (tracePower w k/(r:ℂ))^2/2)

private theorem tc_log_sum (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b^2 < 1) (hF : 0 ≤ F)
    (hd : 32 ≤ (d:ℝ)) (hf : ∀ k, 1 ≤ k → (f k:ℝ) ≤ F*(d:ℝ)^2)
    (hy : ∀ i, ‖(y i:ℂ)‖ ≤ b) (hm : tracePower y 1 = (d:ℂ))
    (hw : ∀ v, ‖(w v:ℂ)‖ ≤ a)
    (hr : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → (d:ℝ) ≤ 2*b^k*‖tracePower y k‖) :
    ∃ E : ℂ, traceCorrection n f y w =
       Complex.exp ((∑ k ∈ range n, tcTaylor f d w (k+1)) + E) ∧
       ‖E‖ ≤ (8192*F/d)*tcGeometric (a*b^2) 0 +
             (32*F*tcVariance y)*tcGeometric (a*b^2) 2 := by
  let t := a*b^2
  let A := 8192*F/d
  let B := 32*F*tcVariance y
  let l (k : ℕ) := (f k:ℂ)*Complex.log (1+tracePower w k/tracePower y k)
  have hV := tcVariance_nonneg y
  have ht : 0 ≤ t := by unfold t; positivity
  have hp : ∀ k ∈ range n, f (k+1) ≠ 0 →
      ‖tracePower w (k+1)/tracePower y (k+1)‖ ≤ 1/2 ∧
      ‖l (k+1) - tcTaylor f d w (k+1)‖ ≤
        A*t^(k+1) + B*(((k+1:ℕ):ℝ)^2*t^(k+1)) := by
    intro k hk hn
    unfold l tcTaylor
    rw [← mul_sub]
    apply tc_scalar ha hb hab hF hd hV (hf _ (Nat.succ_pos k)) (tc_tail_trace hw _)
      (hr _ (Nat.succ_pos k) (mem_range.mp hk) hn)
    simpa only [Complex.ofReal_natCast] using tc_trace_bound hb hy hm (k+1)
  refine ⟨∑ k ∈ range n, (l (k+1) - tcTaylor f d w (k+1)),?_,?_⟩
  · rw [sum_sub_distrib,add_comm _ (_ - _),sub_add_cancel,Complex.exp_sum,traceCorrection]
    refine prod_congr rfl fun k hk => ?_
    unfold l
    by_cases hz : f (k+1) = 0
    · simp [hz]
    have hn : 1 + tracePower w (k+1) / tracePower y (k+1) ≠ 0 := by
      intro h
      have he := (hp k hk hz).1
      rw [eq_neg_of_add_eq_zero_right h,norm_neg,norm_one] at he
      norm_num at he
    rw [Complex.exp_nat_mul,Complex.exp_log hn]
  · apply (norm_sum_le _ _).trans
    have hu (k : ℕ) (hk : k ∈ range n) :
        ‖l (k+1) - tcTaylor f d w (k+1)‖ ≤
        A*t^(k+1) + B*(((k+1:ℕ):ℝ)^2*t^(k+1)) := by
      by_cases hz : f (k+1) = 0
      · simp only [l,tcTaylor,hz,Nat.cast_zero,zero_mul,sub_zero,norm_zero]
        unfold A B
        positivity
      exact (hp k hk hz).2
    apply (sum_le_sum hu).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    have h0 := tc_sum_le ht hab n 0
    simp only [pow_zero,one_mul] at h0
    exact add_le_add (mul_le_mul_of_nonneg_left h0 (by unfold A; positivity))
      (mul_le_mul_of_nonneg_left (tc_sum_le ht hab n 2) (by unfold B; positivity))

/-- Finite bound, uniform on a fixed polydisk. -/
theorem tc_series (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b^2 < 1) (hF : 0 ≤ F)
    (hd : 32 ≤ (d:ℝ)) (hn : ∀ k, n < k → f k = 0)
    (hf : ∀ k, 1 ≤ k → (f k:ℝ) ≤ F*(d:ℝ)^2)
    (hy : ∀ i, ‖(y i:ℂ)‖ ≤ b) (hy' : ∀ i, ‖(y i:ℂ)⁻¹‖ ≤ b)
    (hm : tracePower y 1 = (d:ℂ)) (hw : ∀ v, ‖(w v:ℂ)‖ ≤ a)
    (hr : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → (d:ℝ) ≤ 2*b^k*‖tracePower y k‖) :
    ∃ E : ℂ, traceCorrection n f y w * crossProduct y w = tcMain f d w * Complex.exp E ∧
      ‖E‖ ≤ tcCost a b F * (tcVariance y + 1/d) := by
  have h₁ : a*b < 1 := (mul_le_mul_of_nonneg_left (by nlinarith : b ≤ b^2) ha).trans_lt hab
  have h₂ : a < 1 := (le_mul_of_one_le_right ha hb).trans_lt h₁
  have hp : 0 < (d:ℝ) := by linarith only [hd]
  obtain ⟨e,he,he'⟩ := tc_log_sum ha hb hab hF hd hf hy hm hw hr
  obtain ⟨g,hg,hg'⟩ := tc_cross_bound ha hb h₁ hy' hm hw
  refine ⟨e+g,?_,?_⟩
  · rw [he,hg,tcMain,tcPrincipal,tc_phase hn hp (fun i => (hw i).trans_lt h₂),
      ← Complex.exp_add,← Complex.exp_add,← Finset.mul_sum,Complex.ofReal_natCast]
    unfold tcTaylor
    push_cast
    congr 1
    ring
  · have h0 := tcGeometric_nonneg (by positivity : 0 ≤ a*b^2) 0
    have h2 := tcGeometric_nonneg (by positivity : 0 ≤ a*b^2) 2
    have hh := tcCrossConst_nonneg ha hb
    have hV := tcVariance_nonneg y
    change ‖g‖ ≤ tcCrossConst a b * tcVariance y at hg'
    apply (norm_add_le _ _).trans
    apply (add_le_add he' hg').trans
    unfold tcCost
    rw [div_eq_mul_inv,one_div]
    have h3 : 0 ≤ tcCrossConst a b * (d:ℝ)⁻¹ := by positivity
    have h4 : 0 ≤ 32*F*tcGeometric (a*b^2) 2 * (d:ℝ)⁻¹ := by positivity
    have h5 : 0 ≤ 8192*F*tcGeometric (a*b^2) 0 * tcVariance y := by positivity
    linarith only [h3,h4,h5]

end Hopkins
