import Hopkins.InverseSymmetry
import Hopkins.InverseRay
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A winding certificate for the joined path

It suffices to check a weak upper half-plane condition on the first half
of the image path and real endpoints with the specified signs. In particular
the vertical saddle passage may project onto a constant argument.
-/
namespace Hopkins
open Set Metric
open scoped ComplexConjugate

private theorem reflected_direction (a : ℝ) :
    direction (2*Real.pi-a) = conj (direction a) := by
  rw [direction,direction,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
    sub_mul,Complex.exp_sub,Complex.exp_two_pi_mul_I,← Complex.exp_conj,map_mul,
    Complex.conj_I,Complex.conj_ofReal,mul_neg,Complex.exp_neg,one_div]

private theorem multiply_exponential {y : ℂ} {a : ℝ}
    (h : y = (‖y‖:ℂ) * direction a) (b : ℂ) :
    y * Complex.exp b = (‖y * Complex.exp b‖:ℂ) * direction (a+b.im) := by
  have h₁ : Complex.exp b = (Real.exp b.re:ℂ) * direction b.im := by
    rw [direction, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have h₂ : direction (a+b.im) = direction a * direction b.im := by
    rw [direction,direction,direction,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [norm_mul,Complex.norm_exp,Complex.ofReal_mul,h₂,mul_mul_mul_comm,← h,← h₁]

theorem upper_image_argument {y : ℝ → ℂ} (hc : ContinuousOn y (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, y t ≠ 0)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, y (1-t) = conj (y t))
    (hp : ∀ t ∈ Icc (0:ℝ) (1/2), 0 ≤ (y t).im)
    (h0 : 0 < (y 0).re ∧ (y 0).im = 0)
    (h1 : (y (1/2)).re < 0) :
    ∃ a : ℝ → ℝ, ContinuousOn a (Icc 0 1) ∧ a 0 = 0 ∧ a 1 = 2 * Real.pi ∧
      ∀ t ∈ Icc (0:ℝ) 1, y t = (‖y t‖:ℂ) * direction (a t) := by
  have hh : (1:ℝ)-1/2 = 1/2 := by norm_num
  have him := hs (1/2) (by norm_num)
  rw [hh] at him
  have ha := Complex.arg_eq_pi_iff.mpr ⟨h1,Complex.conj_eq_iff_im.mp him.symm⟩
  have hz := Complex.arg_eq_zero_iff.mpr ⟨h0.1.le,h0.2⟩
  have hl : ContinuousOn (fun t => (y t).arg) (Icc (0:ℝ) (1/2)) := by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (by norm_num)⟩
    have hct := (hc t ht').mono (Icc_subset_Icc le_rfl (show (1:ℝ)/2 ≤ 1 by norm_num))
    by_cases h : y t ∈ Complex.slitPlane
    · exact (Complex.continuousAt_arg h).comp_continuousWithinAt hct
    rw [Complex.mem_slitPlane_iff,not_or,not_lt,not_ne_iff] at h
    have he : (y t).re < 0 := lt_of_le_of_ne h.1 (fun he => hn t ht' (Complex.ext he h.2))
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero he h.2).comp hct
      (show MapsTo y (Icc 0 (1/2)) {z : ℂ | 0 ≤ z.im} from fun _ hu => hp _ hu)
  let a := (Iic (1/2:ℝ)).piecewise (fun t => (y t).arg)
    (fun t => 2*Real.pi - (y (1-t)).arg)
  refine ⟨a,?_,?_,?_,?_⟩
  · apply ContinuousOn.piecewise
    · intro t ht
      rw [frontier_Iic] at ht
      rw [show t = 1/2 from ht.2,hh,ha]
      ring
    · rw [isClosed_Iic.closure_eq]
      exact hl.mono fun t ht => ⟨ht.1.1,ht.2⟩
    · rw [compl_Iic,closure_Ioi]
      refine continuousOn_const.sub (hl.comp (continuousOn_const.sub continuousOn_id) ?_)
      intro t ht
      exact ⟨sub_nonneg.mpr ht.1.2, sub_le_iff_le_add.mpr (by
        have : (1:ℝ)/2 ≤ t := ht.2
        change (1:ℝ) ≤ 1/2 + t
        linarith)⟩
  · simp [a,piecewise,hz]
  · norm_num [a,piecewise,hz]
  · intro t ht
    simp only [a,piecewise,mem_Iic]
    split
    · exact (Complex.norm_mul_exp_arg_mul_I _).symm
    · rw [hs t ht,reflected_direction,← Complex.norm_conj (y t),← Complex.conj_ofReal ‖conj (y t)‖,
        ← map_mul]
      exact (by rw [direction,Complex.norm_mul_exp_arg_mul_I,starRingEnd_self_apply])

theorem turn_from_inverse_image {g : ℂ → ℂ} {q : ℕ} {c : ℝ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hr : ∀ z ∈ ball (0:ℂ) 1, g (conj z) = conj (g z))
    (hc : ContinuousOn c (Icc 0 1)) (hd : ∀ t ∈ Icc (0:ℝ) 1, ‖c t‖ ∈ Ioo (0:ℝ) 1)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, c (1-t) = conj (c t)) (hreal : (c 0).im = 0)
    (hp : ∀ t ∈ Icc (0:ℝ) (1/2), 0 ≤ (inverseMap g q (c t)).im)
    (h0 : 0 < (inverseMap g q (c 0)).re)
    (h1 : (inverseMap g q (c (1/2))).re < 0) : OneTurn c := by
  have hm : MapsTo c (Icc 0 1) (ball (0:ℂ) 1) := fun _ ht => mem_ball_zero_iff.mpr (hd _ ht).2
  have hgc := hg.continuousOn.comp hc hm
  have hcr := Complex.conj_eq_iff_im.mpr hreal
  have hloop := hs 0 (by simp)
  rw [sub_zero,hcr] at hloop
  have hg0 := hr (c 0) (hm (by simp))
  rw [hcr] at hg0
  have hy0 := inverseMap_conj hr q (hm (by simp : (0:ℝ) ∈ Icc 0 1))
  rw [hcr] at hy0
  have hy := (inverseMap_analytic hg q).continuousOn.comp hc hm
  obtain ⟨a,ha,ha₀,ha₁,hea⟩ := upper_image_argument hy
    (fun t ht => (inverseMap_eq_zero_iff g q (c t)).not.mpr (norm_pos_iff.mp (hd t ht).1))
    (fun t ht => by simp only [Function.comp_apply,hs t ht,inverseMap_conj hr q (hm ht)])
    hp ⟨h0,Complex.conj_eq_iff_im.mp hy0.symm⟩ h1
  let b := fun t => g (c t)/(q:ℂ)
  have hb : ContinuousOn b (Icc 0 1) := hgc.div_const _
  have he0 : (b 0).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [show b 0 = g (c 0)/(q:ℂ) from rfl,map_div₀,← hg0,map_natCast]
  refine ⟨hloop,hc,hd,fun t => a t + (b t).im,ha.add (Complex.continuous_im.comp_continuousOn hb),
    by simp only [ha₀,he0,add_zero],?_,?_⟩
  · simp only [ha₁,show b 1 = b 0 by simp [b,hloop],he0,add_zero]
  · intro t ht
    have hu := multiply_exponential (hea t ht) (b t)
    have he : (inverseMap g q ∘ c) t * Complex.exp (b t) = c t := by
      rw [Function.comp_apply,inverseMap,mul_assoc,← Complex.exp_add]
      simp [b]
    rwa [he] at hu

end Hopkins
