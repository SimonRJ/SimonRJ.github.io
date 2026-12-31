import SignLaws.ColourTests
import Contour.AllRatios

/-!
# The contour estimates for several colours

If all colours of a class pass the tests at the mean size of a colour, then the total
numbers of cycles satisfy all estimates that the contour argument uses.
-/
noncomputable section
open Real Finset Filter Topology
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons
open Chord
open Contour.AllRatios

/-- All colours pass the tests, and `f` is the total number of cycles. -/
def Good (c n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ F : Fin c → ℕ → ℕ, (∀ i, Fit (n/c) (F i)) ∧ ∀ k, f k = ∑ i, F i k

variable {c n : ℕ}

theorem mean_top (hc : 0 < c) : Tendsto (fun n : ℕ => n/c) atTop atTop :=
  Nat.tendsto_div_const_atTop hc.ne'

/-- The square root of the total size against the scale of one colour. -/
theorem root_bounds (hc : 0 < c) (n : ℕ) :
    c*√((n/c:ℕ):ℝ) ≤ √((c*n:ℕ):ℝ) ∧ √((c*n:ℕ):ℝ) ≤ c*(√((n/c:ℕ):ℝ)+1) := by
  have cr : (0:ℝ) < c := by exact_mod_cast hc
  have ws : √((n/c:ℕ):ℝ)^2 = ((n/c:ℕ):ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have w0 := Real.sqrt_nonneg ((n/c:ℕ):ℝ)
  have nl : (c:ℝ)*((n/c:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n c
  have nu : (n:ℝ) ≤ (c:ℝ)*(((n/c:ℕ):ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ n hc).le
  push_cast
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow,ws]
    nlinarith only [mul_le_mul_of_nonneg_left nl cr.le]
  · rw [Real.sqrt_le_left (by positivity),mul_pow]
    have a := mul_le_mul_of_nonneg_left nu cr.le
    have b : ((n/c:ℕ):ℝ)+1 ≤ (√((n/c:ℕ):ℝ)+1)^2 := by linarith only [w0,ws]
    nlinarith only [a,mul_le_mul_of_nonneg_left b (sq_nonneg (c:ℝ))]

theorem low_mono {a b : ℕ} (h : √(a:ℝ) ≤ √(b:ℝ)) : lowEnd a ≤ lowEnd b :=
  Nat.floor_le_floor (Real.rpow_le_rpow (Real.sqrt_nonneg _) h (by norm_num))

theorem cycles_sum (hc : 0 < c) {F : Fin c → ℕ → ℕ} {f : ℕ → ℕ} (h : ∀ k, f k = ∑ i, F i k)
    (k : ℕ) : ∑ i, Sweep.cycles (F i) k ≤ Sweep.cycles f k := by
  unfold Sweep.cycles
  by_cases hk : k = 1
  · simp only [if_pos hk,h]
    by_cases z : ∀ i, F i k = 0
    · simp [z]
    push_neg at z
    obtain ⟨j,hj⟩ := z
    rw [← Finset.add_sum_erase _ _ (mem_univ j),← Finset.add_sum_erase _ (fun i => F i k) (mem_univ j)]
    have : ∑ i ∈ univ.erase j, (F i k - 1) ≤ ∑ i ∈ univ.erase j, F i k :=
      sum_le_sum fun i _ => Nat.sub_le _ _
    beta_reduce
    omega
  · simp only [if_neg hk,h]; exact le_rfl

section Regular
variable [Contour.Tilt.Setup]
open Contour.Tilt.Sweep in
theorem paid_sum (hc : Contour.Tilt.col = c)
    (hs : Contour.Tilt.Setup.share = Contour.AllRatios.part/(c:ℝ)^4) :
    ∀ᶠ n : ℕ in atTop, ∀ M, Contour.Tilt.rt M = √((c:ℝ)*n) → ∀ f, Good c n f → Paid M f := by
  have c0 : 0 < c := hc ▸ Contour.Tilt.col_pos
  have c1 : (1:ℝ) ≤ c := by exact_mod_cast c0
  have tp := Contour.Tilt.tol_pos
  have big := expand_columns c0
  have mean := mean_top c0
  have L1 : Tendsto (fun n : ℕ => (lengthScale (n/c):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (length_atTop.comp mean)
  have rt1 : Tendsto (fun n : ℕ => √((n/c:ℕ):ℝ)) atTop atTop := Limit.grow_sqrt.comp mean
  have u6 := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp rt1
  filter_upwards [big.eventually (trace_range upper_pos upper_lt bigRank bigRank_limit),
    mean.eventually (arc (2*c) (by omega) (Contour.Tilt.tol/2) (by positivity)),mean.eventually bands,
    big.eventually (small_gap tp),big.eventually intermediate_fit,
    big.eventually (eventually_gt_atTop 0),mean.eventually (eventually_gt_atTop 0),
    L1.eventually (eventually_ge_atTop (4/Contour.Tilt.tol)),
    rt1.eventually (eventually_ge_atTop 4),u6.eventually (eventually_ge_atTop (2*(c:ℝ)))]
    with n tr sharp band tiny fit np mp Lb r4 r6
  rintro M e f ⟨F,hF,sum⟩ r hr rank x t b R z S xl xh lo hi sep cap pr ref bd
  have e' : Contour.Tilt.rt M = √((c*n:ℕ):ℝ) := by rw [e]; push_cast; rfl
  obtain ⟨rl,ru⟩ := root_bounds c0 n
  set N := c*n with hN
  set m := n/c with hm
  have mr : (1:ℝ) ≤ √(m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast mp)
  have mM : √(m:ℝ) ≤ √(N:ℝ) := le_trans (le_mul_of_one_le_left (by linarith) c1) rl
  have one : 1 ≤ √(N:ℝ) := mr.trans mM
  have cut : Contour.Tilt.Sweep.standard M = lowEnd N := by
    unfold Contour.Tilt.Sweep.standard lowEnd; rw [e']
  set d := (Contour.Tilt.rt M)^x with hd
  have dl : (√(N:ℝ))^(-(2:ℝ)/3) ≤ d := by
    rw [hd,e']; exact rpow_le_rpow_of_exponent_le one xl
  have du : d ≤ (√(N:ℝ))^(-(1:ℝ)/3) := by
    rw [hd,e']; exact rpow_le_rpow_of_exponent_le one xh
  obtain ⟨dp,y1,y2,y3⟩ := intermediate_scale one dl du
  have tol1 : Contour.Tilt.tol ≤ 1/100 := by linarith only [Contour.Tilt.tol_le]
  have lpos : (0:ℝ) < lengthScale m := by exact_mod_cast length_positive mp
  have L2 : c+1 ≤ Contour.Tilt.tol/2*(c*(lengthScale m:ℝ)) := by
    have a := (div_le_iff₀ tp).mp Lb
    nlinarith only [mul_le_mul_of_nonneg_left a (by linarith : (0:ℝ) ≤ c),c1]
  have a1 := Saddle.alpha_bounds.1
  have a2 := Saddle.alpha_bounds.2
  change Limit.alpha ≤ 36/25 at a2
  have ap := Limit.alpha_pos
  have lm := (length_bounds m).1
  have ln := (length_bounds N).2
  -- the scale of the total size against the sum of the scales
  have scale : (1-Contour.Tilt.tol)*(lengthScale N:ℝ) ≤
      (1-Contour.Tilt.tol/2)*(c*(lengthScale m:ℝ)) := by
    have a : √(N:ℝ)/Limit.alpha ≤ c*(lengthScale m:ℝ)+c := by
      calc √(N:ℝ)/Limit.alpha ≤ c*(√(m:ℝ)+1)/Limit.alpha := div_le_div_of_nonneg_right ru ap.le
        _ = c*(√(m:ℝ)/Limit.alpha)+c/Limit.alpha := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left lm (by linarith))
            (div_le_self (by linarith) a1)
    have b : (lengthScale N:ℝ) ≤ c*(lengthScale m:ℝ)+c+1 := by linarith only [a,ln]
    have q := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1-Contour.Tilt.tol)
    linarith only [q,L2,mul_nonneg tp.le (by linarith : 0 ≤ (c:ℝ)+1)]
  have root : √(N:ℝ) ≤ 2*(c*(lengthScale m:ℝ)) := by
    have a : √(m:ℝ) ≤ 36/25*(lengthScale m:ℝ) := by
      rw [div_le_iff₀ ap] at lm
      nlinarith only [lm,mul_le_mul_of_nonneg_left a2 lpos.le]
    have b : √(m:ℝ)+1 ≤ 2*(lengthScale m:ℝ) := by linarith only [a,r4]
    nlinarith only [ru,mul_le_mul_of_nonneg_left b (by linarith : (0:ℝ) ≤ c)]
  have pw : (√(N:ℝ))^((2:ℝ)/3) ≤ 2*c*(√(m:ℝ))^((2:ℝ)/3) := by
    have a : √(N:ℝ) ≤ 2*c*√(m:ℝ) := ru.trans (by nlinarith only [mr,c1])
    refine (Real.rpow_le_rpow (by linarith) a (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ 2*c) (by norm_num :
      (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)
  have t0 : 0 < t := by linarith only [lo,dp]
  have q0 : 0 ≤ exp (-t) := (exp_pos _).le
  -- the arc estimate
  have arcs : (1-Contour.Tilt.tol)*Kernel.gain z (exp (-t)) * (lengthScale N:ℝ) ≤
      Comparison.chargeSum z (exp (-t)) f (lowEnd N) := by
    have tl : (√(m:ℝ))^(-(2:ℝ)/3)/(2*(2*c:ℕ)) ≤ t := by
      have h1 : 0 < (√(m:ℝ))^((2:ℝ)/3) := by positivity
      have h2 : 0 < (√(N:ℝ))^((2:ℝ)/3) := by positivity
      have b : ((√(m:ℝ))^((2:ℝ)/3))⁻¹ ≤ 2*c*((√(N:ℝ))^((2:ℝ)/3))⁻¹ := by
        rw [inv_eq_one_div,← div_eq_mul_inv,div_le_div_iff₀ h1 h2]
        linarith only [pw]
      have := dl.trans (show d ≤ 2*t from lo)
      rw [neg_div,Real.rpow_neg (by positivity)] at this ⊢
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith only [b,this,c1]
    have tu : t ≤ 2*(√(m:ℝ))^(-(1:ℝ)/3) := by
      refine hi.trans (mul_le_mul_of_nonneg_left (du.trans ?_) (by norm_num))
      exact Real.rpow_le_rpow_of_nonpos (by linarith) mM (by norm_num)
    have each (i : Fin c) := sharp (F i) (hF i).tests t tl tu z
    have s1 : ∑ i : Fin c, Comparison.chargeSum z (exp (-t)) (F i) (lowEnd m) ≤
        Comparison.chargeSum z (exp (-t)) f (lowEnd N) := by
      unfold Comparison.chargeSum
      rw [sum_comm]
      refine le_trans (sum_le_sum fun k _ => ?_) (sum_le_sum_of_subset_of_nonneg
        (range_mono (low_mono mM)) fun k _ _ => mul_nonneg (by positivity) (Kernel.nonneg z _))
      rw [← sum_mul,← sum_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (Kernel.nonneg z _)
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      unfold Comparison.removed
      by_cases h1 : k+1 = 1
      · simp [h1]
      · simp only [if_neg h1,sum]; exact le_rfl
    have s2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin c))) => each i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s2
    refine le_trans ?_ (s2.trans s1)
    have g := mul_le_mul_of_nonneg_left scale (Comparison.gain_nonneg z q0)
    linarith only [g]
  have test : exp (-4)*angleConstant*√(N:ℝ)*(min 1 (‖z.val-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd N)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(Chord.D z.val k)^2 := by
    have yl : (√(m:ℝ))^((1:ℝ)/3) ≤ 1/d :=
      (Real.rpow_le_rpow (by linarith) mM (by norm_num)).trans y1
    have yu : 1/d ≤ √(m:ℝ) := by
      refine (y2.trans pw).trans ((mul_le_mul_of_nonneg_right r6 (by positivity)).trans_eq ?_)
      change (√(m:ℝ))^((1:ℝ)/3)*(√(m:ℝ))^((2:ℝ)/3) = _
      rw [← Real.rpow_add (by linarith)]
      norm_num
    have each (i : Fin c) := band (F i) (hF i) (1/d) yl yu z
    have s2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin c))) => each i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at s2
    rw [show (1/d)*‖z.val-1‖ = ‖z.val-1‖/d by ring] at s2
    have s3 := mul_le_mul_of_nonneg_left s2 (exp_pos (-4)).le
    rw [mul_sum] at s3
    have s4 : exp (-4)*angleConstant*√(N:ℝ)*(min 1 (‖z.val-1‖/d))^2 ≤
        exp (-4)*(c*(amp/4194304*lengthScale m*(min 1 (‖z.val-1‖/d))^2)) := by
      have w : 0 ≤ exp (-4)*angleConstant*(min 1 (‖z.val-1‖/d))^2 := by
        have := angleConstant_pos; positivity
      have := mul_le_mul_of_nonneg_left root w
      unfold angleConstant at this ⊢
      linarith only [this]
    refine s4.trans (s3.trans ?_)
    let J' := (Icc 1 (lowEnd N)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d)
    have incl : bandZone m (1/d) ⊆ J' := by
      intro k hk
      obtain ⟨m',l,u⟩ := mem_filter.mp hk
      have km := (mem_Icc.mp m').1
      have p : k ≤ lowEnd N := Nat.le_floor (u.trans
        ((mul_le_mul_of_nonneg_left y2 (by norm_num)).trans fit))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,p⟩,l,u.trans_eq (by ring)⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (by intros; positivity))
    apply sum_le_sum
    intro k hk
    have u := (mem_filter.mp (incl hk)).2.2
    have e : -4 ≤ -(k:ℝ)*t := by
      linarith only [(le_div_iff₀ dp).mp u,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) k)]
    rw [← sum_mul,← mul_assoc,mul_comm (exp (-4))]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.mpr e) (exp_pos _).le
      (Nat.cast_nonneg _)) (sq_nonneg _)
    exact_mod_cast cycles_sum c0 sum k
  rw [← upper_tol] at tol1 tp tiny arcs sep
  have v := pair_payment (S:=S) (R:=R) np tp tol1 t0
    (hi.trans ((mul_le_mul_of_nonneg_left du (by norm_num)).trans tiny)) sep cap
    (by linarith only [tiny,tol1,cap,du]) pr z
    (tr S (by
      intro k kl ku
      rw [← cut] at ku
      obtain ⟨p,q⟩ := ref k kl ku
      refine ⟨p,q.trans ?_⟩
      rw [upper_tol]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast bigRank_ge e' rank)
        (by linarith only [Contour.Tilt.tol_pos])))
    (by
      intro k kl ku ka kb
      rw [← cut] at ku
      exact bd k kl ku ka kb) arcs test
  rw [← cut,upper_tol,← e'] at v
  refine le_trans (add_le_add_left ?_ _) v
  change Contour.Tilt.tol*Contour.Tilt.Setup.share*_ ≤ _
  apply mul_le_mul_of_nonneg_right
  · unfold paymentFactor
    apply mul_le_mul_of_nonneg_left _ Contour.Tilt.tol_pos.le
    rw [hs]
    exact (div_le_self part_pos.le (one_le_pow₀ c1)).trans (min_le_left _ _)
  · have a : 0 ≤ OPAC038.Tilt.Sweep.V z d := Real.log_nonneg (by
      linarith only [show 0 ≤ ‖z.val-1‖^2/d^2 by positivity])
    have b : 0 ≤ OPAC038.Tilt.Sweep.U z d := le_min zero_le_one (by positivity)
    have c : 0 ≤ Contour.Tilt.rt M/R^2 := div_nonneg (Contour.Tilt.rt_nonneg M) (sq_nonneg R)
    exact add_nonneg a (mul_nonneg c b)

end Regular
end SignLaws.Colours
