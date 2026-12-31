import SignLaws.Block
import SignLaws.Cosum
import Hopkins.Deletion
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-!
# The size of a hook generating function on the unit circle

For all but a small share of the partitions of `n`, the product of
`|1 - y^m|` over the parts `m` is at most `exp(C √n)`, simultaneously for all
`y` on the unit circle.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace SignLaws.Sup
open OPAC038 OPAC038.Limit OPAC038.Singletons OPAC038.CycleWeights
open SignLaws.Block SignLaws.Cosum

/-! ### First moments -/

theorem part_le {n : ℕ} {f : ℕ → ℕ} (hf : OPAC038.Profile n f) (m : ℕ) : m*f m ≤ n := by
  rcases Nat.eq_zero_or_pos m with h|h
  · rw [h,zero_mul]; exact Nat.zero_le _
  rcases le_or_lt m n with c|c
  · have := single_le_sum (f:=fun i => i*f i) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨h,c⟩ : m ∈ Icc 1 n)
    rwa [sum_of_profile le_rfl hf] at this
  · rw [hf.2.1 m c,mul_zero]; exact Nat.zero_le _

theorem survivors {n m k : ℕ} (hm : 0 < m) (h : m*k ≤ n) :
    #{f ∈ rows n | k ≤ f m} = p (n-m*k) := by
  rcases Nat.eq_zero_or_pos k with k0|k0
  · subst k0
    simp only [Nat.zero_le,filter_True,mul_zero,Nat.sub_zero]
    rw [rows,List.toFinset_card_of_nodup (columns_nd _)]; rfl
  set g : ℕ → ℕ := Pi.single m k with hg
  have mn : m ≤ n := (Nat.le_mul_of_pos_right m k0).trans h
  have g' (i : ℕ) (hi : i ≠ m) : g i = 0 := by rw [hg,Pi.single_eq_of_ne hi]
  have gm : g m = k := by rw [hg,Pi.single_eq_same]
  have w : OPAC038.weight n g = m*k := by
    rw [CycleWeights.weight_eq,sum_eq_single_of_mem m (mem_Icc.mpr ⟨hm,mn⟩)
      fun i _ hi => by rw [g' i hi,mul_zero],gm]
  have := Hopkins.survival_count n g (g' 0 (by omega)) (fun i hi => g' i (by omega)) (by rw [w]; exact h)
  rw [w] at this
  rw [← this,← List.toFinset_card_of_nodup ((columns_nd _).filter _),List.toFinset_filter,rows]
  congr 1
  refine filter_congr fun f _ => ?_
  rw [Hopkins.survives_iff]
  constructor
  · intro a i
    by_cases c : i = m
    · rw [c,gm]; exact a
    · rw [g' i c]; exact Nat.zero_le _
  · intro a
    have := a m
    rwa [gm] at this

theorem average : ∃ (C : ℝ) (n₁ : ℕ), 0 < C ∧ 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ m ≥ 1,
    ∑ f ∈ rows n, (f m:ℝ) ≤ C * mean (alpha/√(n:ℝ)) m * p n := by
  obtain ⟨C,n₁,C0,h1,L⟩ := Line.line
  refine ⟨C,n₁,C0,h1,fun n hn m hm => ?_⟩
  have np : (1:ℝ) ≤ n := by exact_mod_cast h1.trans hn
  have al := alpha_pos
  set t := alpha/√(n:ℝ) with ht
  have t0 : 0 < t := by have := Real.sqrt_pos.mpr (show (0:ℝ) < n by linarith); positivity
  have pn := positive_p n
  set y := exp (-(t*m)) with hy
  have y0 : 0 < y := exp_pos _
  have y1 : y < 1 := Real.exp_lt_one_iff.mpr (by
    have : (0:ℝ) < m := by exact_mod_cast hm
    have := mul_pos t0 this; linarith)
  have e : ∑ f ∈ rows n, (f m:ℝ) = ∑ k ∈ range n, (#{f ∈ rows n | k+1 ≤ f m}:ℝ) := by
    simp_rw [card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun f hf => ?_
    have := part_le (CycleWeights.mem.mp hf) m
    have : f m ≤ n := (Nat.le_mul_of_pos_left _ hm).trans this
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have : (range n).filter (fun k => k+1 ≤ f m) = range (f m) := by
      ext k; simp only [mem_filter,mem_range]; omega
    rw [this,card_range]
  rw [e]
  have each : ∀ k ∈ range n, (#{f ∈ rows n | k+1 ≤ f m}:ℝ) ≤ C*p n*(y*y^k) := by
    intro k _
    by_cases h : m*(k+1) ≤ n
    · rw [survivors hm h]
      refine (L n hn _).trans (le_of_eq ?_)
      have : alpha*(((n-m*(k+1):ℕ):ℝ)-n)/√(n:ℝ) = ((k+1:ℕ):ℝ)*(-(t*m)) := by
        rw [Nat.cast_sub h,ht]; push_cast; ring
      rw [this,exp_nat_mul,pow_succ]; ring
    · have : (rows n).filter (fun f => k+1 ≤ f m) = ∅ := by
        refine filter_eq_empty_iff.mpr fun f hf c => h ?_
        exact (Nat.mul_le_mul_left m c).trans (part_le (CycleWeights.mem.mp hf) m)
      rw [this]; simp only [card_empty,Nat.cast_zero]; positivity
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum,← mul_sum]
  have g : ∑ k ∈ range n, y^k ≤ (1-y)⁻¹ := by
    rw [← tsum_geometric_of_lt_one y0.le y1]
    exact (summable_geometric_of_lt_one y0.le y1).sum_le_tsum _ fun j _ => pow_nonneg y0.le _
  calc _ ≤ C*p n*(y*(1-y)⁻¹) := by gcongr
    _ = _ := by unfold mean; rw [← hy]; ring

/-- Markov's inequality for a nonnegative function on cycle types. -/
theorem markov {n : ℕ} (F : (ℕ → ℕ) → ℝ) (h0 : ∀ f ∈ rows n, 0 ≤ F f) {a E : ℝ} (ha : 0 < a)
    (hE : ∑ f ∈ rows n, F f ≤ E) : (#{f ∈ rows n | a < F f}:ℝ) ≤ E/a := by
  rw [le_div_iff₀ ha,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ hE
  refine (sum_le_sum fun f hf => (mem_filter.mp hf).2.le).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f hf _ => h0 f hf)

/-! ### The mean -/

theorem weight_mono {t : ℝ} (ht : 0 < t) {j : ℕ} (hj : 1 ≤ j) :
    ((j+1:ℕ):ℝ)*mean t (j+1) ≤ j*mean t j := by
  have j0 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have e : exp (-(t*((j+1:ℕ):ℝ))) = exp (-(t*j))*exp (-t) := by
    rw [← exp_add]; congr 1; push_cast; ring
  unfold mean
  rw [e]
  have a0 := exp_pos (-(t*j))
  have b0 := exp_pos (-t)
  have a1 : exp (-(t*j)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have b1 : exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have a2 := add_one_le_exp (-(t*j))
  have b2 : exp (-t)*(1+t) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp t) b0.le
    rw [← exp_add,neg_add_cancel,exp_zero] at this; linarith
  generalize exp (-(t*j)) = a at *
  generalize exp (-t) = b at *
  have ab : a*b < 1 := by nlinarith
  rw [mul_div_assoc',mul_div_assoc',div_le_div_iff₀ (by linarith) (by linarith)]
  push_cast
  have k1 : b*(j+1-a) ≤ j := by
    have : b*(j+1-a) ≤ b*(j*(1+t)) := mul_le_mul_of_nonneg_left (by linarith) b0.le
    have : j*(b*(1+t)) ≤ j*1 := mul_le_mul_of_nonneg_left b2 (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left k1 a0.le
  nlinarith

theorem mean_le' {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 1 ≤ m) : mean t m ≤ 1/(t*m) := by
  have : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]; exact mean_le ht hm

theorem base_pos (m : ℕ) (β : ℝ) :
    1/((m:ℝ)+1)^2 ≤ ‖(1:ℂ) - rad m * Complex.exp ((2*π*(m*β) : ℝ)*Complex.I)‖ := by
  refine le_trans (le_of_eq ?_) (norm_sub_norm_le _ _)
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,norm_one,norm_eq_abs,
    abs_of_nonneg (rad_nonneg m)]
  unfold rad; ring

theorem L_abs (m : ℕ) (hm : 1 ≤ m) (β : ℝ) : |L m β| ≤ 2*log (m+1) := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have l : -(2*log (m+1)) ≤ L m β := by
    have := log_le_log (by positivity) (base_pos m β)
    rw [one_div,log_inv,log_pow] at this
    rw [Nat.cast_ofNat] at this; exact this
  have u : L m β ≤ 2*log (m+1) := by
    have a : ‖(1:ℂ) - rad m * Complex.exp ((2*π*(m*β) : ℝ)*Complex.I)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,norm_one,norm_eq_abs,
        abs_of_nonneg (rad_nonneg m)]
      linarith [rad_lt m]
    have b0 : 0 < ‖(1:ℂ) - rad m * Complex.exp ((2*π*(m*β) : ℝ)*Complex.I)‖ :=
      lt_of_lt_of_le (by positivity) (base_pos m β)
    have := log_le_log b0 a
    have c : log 2 ≤ log (m+1) := log_le_log (by norm_num) (by linarith)
    have := log_nonneg (show (1:ℝ) ≤ m+1 by linarith)
    unfold L; linarith
  exact abs_le.mpr ⟨l,u⟩

theorem L_period (m : ℕ) (β : ℝ) (z : ℤ) : L m (β+z) = L m β := by
  unfold L
  have : ((2*π*(m*(β+z)) : ℝ):ℂ)*Complex.I = ((2*π*(m*β) : ℝ):ℂ)*Complex.I +
      ((m*z : ℤ):ℂ)*(2*π*Complex.I) := by push_cast; ring
  rw [this,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem chord (u : ℝ) : ‖Complex.exp (Complex.I*(u:ℂ)) - 1‖ ≤ |u| := by
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg u) |>.2
  rw [sq_abs,← Complex.normSq_eq_norm_sq,mul_comm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    Complex.one_re,Complex.one_im,sub_zero]
  nlinarith [one_sub_sq_div_two_le_cos (x:=u),sin_sq_add_cos_sq u]

theorem L_close (m : ℕ) (β γ : ℝ) : L m β ≤ L m γ + 7*((m:ℝ)+1)^3*|β-γ| := by
  set z := (1:ℂ) - rad m * Complex.exp ((2*π*(m*β) : ℝ)*Complex.I) with hz
  set w := (1:ℂ) - rad m * Complex.exp ((2*π*(m*γ) : ℝ)*Complex.I) with hw
  have z0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) (base_pos m β)
  have w1 := base_pos m γ
  rw [← hw] at w1
  have w0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) w1
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have d : ‖z-w‖ ≤ 7*(m+1)*|β-γ| := by
    have e : z-w = rad m*(Complex.exp ((2*π*(m*γ) : ℝ)*Complex.I) -
        Complex.exp ((2*π*(m*β) : ℝ)*Complex.I)) := by rw [hz,hw]; ring
    rw [e,norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg (rad_nonneg m)]
    have f : ‖Complex.exp ((2*π*(m*γ) : ℝ)*Complex.I) -
        Complex.exp ((2*π*(m*β) : ℝ)*Complex.I)‖ ≤ |2*π*(m*γ)-2*π*(m*β)| := by
      have g : Complex.exp ((2*π*(m*γ) : ℝ)*Complex.I) - Complex.exp ((2*π*(m*β) : ℝ)*Complex.I) =
          Complex.exp ((2*π*(m*β) : ℝ)*Complex.I)*
            (Complex.exp (Complex.I*((2*π*(m*γ)-2*π*(m*β) : ℝ):ℂ)) - 1) := by
        rw [mul_sub,← Complex.exp_add,mul_one]; congr 2; push_cast; ring
      rw [g,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
      exact chord _
    have h : |2*π*(m*γ)-2*π*(m*β)| = 2*π*m*|β-γ| := by
      rw [show 2*π*(m*γ)-2*π*(m*β) = 2*π*m*(γ-β) by ring,abs_mul,abs_of_nonneg (by positivity),
        abs_sub_comm]
    rw [h] at f
    have : 2*π*m*|β-γ| ≤ 7*(m+1)*|β-γ| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      nlinarith [pi_lt_d2,pi_pos]
    have := mul_le_mul (rad_lt m).le (f.trans this) (norm_nonneg _) zero_le_one
    linarith
  have q : ‖z‖ ≤ ‖w‖*(1+7*((m:ℝ)+1)^3*|β-γ|) := by
    have a : ‖z‖ ≤ ‖w‖+‖z-w‖ := by
      have := norm_add_le w (z-w); rwa [add_sub_cancel] at this
    have b : 7*((m:ℝ)+1)*|β-γ| ≤ ‖w‖*(7*((m:ℝ)+1)^3*|β-γ|) := by
      calc _ = 1/((m:ℝ)+1)^2*(7*((m:ℝ)+1)^3*|β-γ|) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right w1 (by positivity)
    linarith
  have := log_le_log z0 q
  have p1 : 0 < 1+7*((m:ℝ)+1)^3*|β-γ| := by positivity
  rw [log_mul w0.ne' p1.ne'] at this
  have := log_le_sub_one_of_pos p1
  change log ‖z‖ ≤ log ‖w‖ + _
  linarith

/-- The mean of the logarithm is bounded above. -/
theorem mean_sum {t : ℝ} (ht : 0 < t) (M : ℕ) (β : ℝ) :
    ∑ m ∈ Icc 2 M, mean t m*L m β ≤ (8/c₀+704+4)/t := by
  have K0 : 0 ≤ 8/c₀+704 := by have := c₀_pos; positivity
  have h := abel (a:=fun m : ℕ => 1/(m:ℝ)*L m β) (w:=fun j : ℕ => j*mean t j) (K:=8/c₀+704) 1
    (fun j => by
      rcases Nat.eq_zero_or_pos j with h|h
      · simp [h]
      · exact mul_nonneg (Nat.cast_nonneg _) (mean_pos ht h).le)
    (fun j hj => weight_mono ht hj) K0 (M+1) (fun Z _ => by
      rcases Nat.eq_zero_or_pos Z with h|h
      · subst h; simpa using K0
      · have : Ico 1 Z = Icc 1 (Z-1) := by ext x; simp only [mem_Ico,mem_Icc]; omega
        rw [this]; exact bounded β _)
  have e : ∑ m ∈ Ico 1 (M+1), (m*mean t m)*(1/(m:ℝ)*L m β) = ∑ m ∈ Ico 1 (M+1), mean t m*L m β :=
    sum_congr rfl fun m hm => by
      have : (0:ℝ) < m := by exact_mod_cast (mem_Ico.mp hm).1
      field_simp; ring
  rw [e] at h
  have m1 := mean_le' ht (le_refl 1)
  have mp := (mean_pos ht one_pos).le
  simp only [Nat.cast_one,mul_one,one_mul] at m1 h
  have t1 : 0 < 1/t := by positivity
  rcases Nat.eq_zero_or_pos M with M0|M0
  · subst M0; simp only [show Icc 2 0 = (∅ : Finset ℕ) by rfl,sum_empty]; positivity
  rw [sum_eq_sum_Ico_succ_bot (by omega)] at h
  have s : Icc 2 M = Ico (1+1) (M+1) := by ext x; simp only [mem_Ico,mem_Icc]; omega
  rw [s]
  have l := L_abs 1 le_rfl β
  have l2 : log (((1:ℕ):ℝ)+1) ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < ((1:ℕ):ℝ)+1 by positivity)
    push_cast at this ⊢; linarith
  have a1 : -(4*(1/t)) ≤ mean t 1*L 1 β := by
    have : -4 ≤ L 1 β := by linarith [(abs_le.mp l).1]
    have := mul_le_mul_of_nonneg_left this mp
    linarith
  have a2 := mul_le_mul_of_nonneg_right m1 K0
  have : (8/c₀+704+4)/t = 1/t*(8/c₀+704)+4*(1/t) := by ring
  rw [this]; linarith

/-! ### One block of part sizes -/

def blk (t : ℝ) (j : ℕ) : Finset ℕ :=
  (Ico (256^j) (256^(j+1))).filter fun m => m ≠ 1 ∧ t*m ≤ 1

theorem mem_blk {t : ℝ} {j m : ℕ} (h : m ∈ blk t j) :
    (256:ℝ)^j ≤ m ∧ (m:ℝ)+1 ≤ 256^(j+1) ∧ 2 ≤ m ∧ t*m ≤ 1 := by
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  obtain ⟨a1,a2⟩ := mem_Ico.mp a
  have : 0 < 256^j := by positivity
  refine ⟨by exact_mod_cast a1,by exact_mod_cast a2,by omega,c⟩

theorem card_blk (t : ℝ) (j : ℕ) : (#(blk t j):ℝ) ≤ 255*256^j := by
  have : #(blk t j) ≤ 255*256^j := by
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [Nat.card_Ico,pow_succ]; omega
  exact_mod_cast this

theorem mean_blk {t : ℝ} (ht : 0 < t) {j m : ℕ} (h : m ∈ blk t j) :
    0 < mean t m ∧ mean t m ≤ 1/(t*256^j) := by
  obtain ⟨a,_,b,_⟩ := mem_blk h
  refine ⟨mean_pos ht (by omega),(mean_le' ht (by omega)).trans ?_⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem mean_total {t : ℝ} (ht : 0 < t) (j : ℕ) : ∑ m ∈ blk t j, mean t m ≤ 255/t := by
  refine (sum_le_sum fun m hm => (mean_blk ht hm).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc _ ≤ 255*256^j*(1/(t*256^j)) := mul_le_mul_of_nonneg_right (card_blk t j) (by positivity)
    _ = _ := by field_simp; ring

theorem lin_pow (j : ℕ) : (j:ℝ)+1 ≤ 2^j := by
  have := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) j
  norm_num at this; linarith

theorem sq_pow (j : ℕ) : ((j:ℝ)+1)^2 ≤ 4*2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rcases Nat.lt_or_ge j 2 with h|h
    · interval_cases j <;> norm_num
    · have : (2:ℝ) ≤ j := by exact_mod_cast h
      rw [pow_succ (2:ℝ) j]; push_cast; nlinarith

theorem L_blk {t : ℝ} {j m : ℕ} (h : m ∈ blk t j) (β : ℝ) : |L m β| ≤ 12*(j+1) := by
  obtain ⟨_,a,b,_⟩ := mem_blk h
  refine (L_abs m (by omega) β).trans ?_
  have := log_le_log (by positivity) a
  rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul,log_pow] at this
  push_cast at this
  have : 8*((j:ℝ)+1)*log 2 ≤ 8*(j+1)*0.7 := by
    have := Real.log_two_lt_d9
    gcongr; linarith
  nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

/-- A large deviation for one block and one point of the circle. -/
theorem deviation : ∃ (C : ℝ) (n₁ : ℕ), 0 < C ∧ 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ (j : ℕ) (β K : ℝ),
    (#{f ∈ rows n | ∑ m ∈ blk (alpha/√(n:ℝ)) j, mean (alpha/√(n:ℝ)) m*L m β +
        K/(alpha/√(n:ℝ)*2^j) < ∑ m ∈ blk (alpha/√(n:ℝ)) j, f m*L m β}:ℝ) ≤
      C*exp (576*32^j-K*32^j/48)*p n := by
  obtain ⟨C,n₁,C0,h1,mo⟩ := moment
  refine ⟨C,n₁,C0,h1,fun n hn j β K => ?_⟩
  have np : (1:ℝ) ≤ n := by exact_mod_cast h1.trans hn
  have al := alpha_pos
  have mo := mo n hn (blk (alpha/√(n:ℝ)) j)
  set t := alpha/√(n:ℝ) with ht
  have t0 : 0 < t := by have := Real.sqrt_pos.mpr (show (0:ℝ) < n by linarith); positivity
  have pn := positive_p n
  set lam := t*64^j/48 with hl
  have l0 : 0 < lam := by positivity
  set η : ℝ := (j+1)/(4*4^j) with he
  have η0 : 0 ≤ η := by positivity
  have p64 : (64:ℝ)^j*4^j = 256^j := by rw [← mul_pow]; norm_num
  have η1 : η ≤ 1/4 := by
    rw [he,div_le_div_iff₀ (by positivity) (by norm_num)]
    have a := lin_pow j
    have b : (2:ℝ)^j ≤ 4^j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    linarith
  -- the size of the exponents
  have H (m : ℕ) (hm : m ∈ blk t j) : |lam*L m β| ≤ t*256^j*η := by
    rw [abs_mul,abs_of_pos l0]
    calc lam*|L m β| ≤ lam*(12*(j+1)) := mul_le_mul_of_nonneg_left (L_blk hm β) l0.le
      _ = _ := by rw [hl,he,← p64]; field_simp; ring
  have H1 (m : ℕ) (hm : m ∈ blk t j) : |lam*L m β| ≤ η := by
    refine (H m hm).trans (mul_le_of_le_one_left η0 ?_)
    obtain ⟨a,_,_,b⟩ := mem_blk hm
    exact (mul_le_mul_of_nonneg_left a t0.le).trans b
  have H2 (m : ℕ) (hm : m ∈ blk t j) : mean t m*|lam*L m β| ≤ η := by
    obtain ⟨a,b⟩ := mean_blk t0 hm
    calc _ ≤ 1/(t*256^j)*(t*256^j*η) := mul_le_mul b (H m hm) (abs_nonneg _) (by positivity)
      _ = η := by field_simp
  have M := mo (fun m => lam*L m β)
    (fun h => by have := (mem_blk h).2.2.1; omega) (fun h => by have := (mem_blk h).2.2.1; omega)
    (fun m hm => (mem_blk hm).2.2.2) (fun m hm => (H1 m hm).trans (by linarith))
    (fun m hm => (H2 m hm).trans η1)
  -- the two losses
  have r1 : 16*√(#(blk t j)+1:ℝ) ≤ 256*32^j := by
    have : √(#(blk t j)+1:ℝ) ≤ 16*16^j := by
      rw [Real.sqrt_le_left (by positivity)]
      have e : (16*16^j:ℝ)^2 = 256*256^j := by
        rw [mul_pow,← pow_mul,mul_comm j 2,pow_mul]; norm_num
      rw [e]
      have : (1:ℝ) ≤ 256^j := one_le_pow₀ (by norm_num)
      linarith [card_blk t j]
    have : (16:ℝ)^j ≤ 32^j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    linarith
  have r2 : ∑ m ∈ blk t j, (mean t m*(lam*L m β) + (mean t m+4*mean t m^2)*(lam*L m β)^2) ≤
      lam*∑ m ∈ blk t j, mean t m*L m β + 320*32^j := by
    rw [sum_add_distrib]
    have e : ∑ m ∈ blk t j, mean t m*(lam*L m β) = lam*∑ m ∈ blk t j, mean t m*L m β := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [e]
    have : ∑ m ∈ blk t j, (mean t m+4*mean t m^2)*(lam*L m β)^2 ≤ ∑ m ∈ blk t j, 5*η^2 := by
      refine sum_le_sum fun m hm => ?_
      have a := H1 m hm
      have b := H2 m hm
      have c := (mean_blk t0 hm).1.le
      rw [← sq_abs (lam*L m β)]
      have x0 := abs_nonneg (lam*L m β)
      generalize |lam*L m β| = x at *
      have e1 : mean t m*x*x ≤ η*η := mul_le_mul b a x0 η0
      have e2 : (mean t m*x)*(mean t m*x) ≤ η*η := mul_le_mul b b (mul_nonneg c x0) η0
      calc _ = mean t m*x*x+4*((mean t m*x)*(mean t m*x)) := by ring
        _ ≤ η*η+4*(η*η) := by linarith
        _ = _ := by ring
    have : ∑ m ∈ blk t j, 5*η^2 ≤ 320*32^j := by
      rw [sum_const,nsmul_eq_mul]
      calc (#(blk t j):ℝ)*(5*η^2) ≤ 255*256^j*(5*η^2) :=
            mul_le_mul_of_nonneg_right (card_blk t j) (by positivity)
        _ = 255*5/16*(j+1)^2*16^j := by
            rw [he,show (256:ℝ) = 16*4*4 by norm_num,mul_pow,mul_pow]; field_simp; ring
        _ ≤ 255*5/16*(4*2^j)*16^j := by have := sq_pow j; gcongr
        _ = 255*5/4*(2*16)^j := by rw [mul_pow]; ring
        _ ≤ _ := by
            have : (0:ℝ) < 32^j := by positivity
            rw [show (2*16:ℝ) = 32 by norm_num]
            linarith
    linarith
  set a := ∑ m ∈ blk t j, mean t m*L m β + K/(t*2^j) with ha
  have step : (#{f ∈ rows n | a < ∑ m ∈ blk t j, f m*L m β}:ℝ)*exp (lam*a) ≤
      ∑ f ∈ rows n, exp (∑ m ∈ blk t j, f m*(lam*L m β)) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum fun f hf => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ => (exp_pos _).le)
    refine exp_le_exp.mpr ?_
    have : ∑ m ∈ blk t j, (f m:ℝ)*(lam*L m β) = lam*∑ m ∈ blk t j, f m*L m β := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hf).2.le l0.le
  have E := exp_pos (lam*a)
  rw [← mul_le_mul_right E]
  refine (step.trans M).trans ?_
  have la : lam*a = lam*∑ m ∈ blk t j, mean t m*L m β + K*32^j/48 := by
    rw [ha,mul_add]; congr 1
    rw [hl,show (64:ℝ) = 32*2 by norm_num,mul_pow]; field_simp; ring
  calc _ ≤ C*exp (256*32^j)*exp (lam*∑ m ∈ blk t j, mean t m*L m β + 320*32^j)*p n := by gcongr
    _ = C*exp (576*32^j-K*32^j/48)*p n*exp (lam*a) := by
        rw [la]
        have h : exp (256*32^j)*exp (lam*∑ m ∈ blk t j, mean t m*L m β + 320*32^j) =
            exp (576*32^j-K*32^j/48)*exp (lam*∑ m ∈ blk t j, mean t m*L m β + K*32^j/48) := by
          rw [← exp_add,← exp_add]; congr 1; ring
        linear_combination C*p n*h

theorem halves (J : ℕ) : ∑ j ∈ range J, (1/2:ℝ)^j ≤ 2 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0:ℝ) < (1/2)^J := by positivity
  rw [div_le_iff_of_neg (by norm_num)]; linarith

def unit (x : ℝ) : ℝ := ‖(1:ℂ) - Complex.exp ((2*π*x : ℝ)*Complex.I)‖

theorem unit_le (x : ℝ) : unit x ≤ exp 1 := by
  have : unit x ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I,norm_one]; norm_num
  linarith [add_one_le_exp (1:ℝ)]

/-- Moving the point into the disc costs very little. -/
theorem unit_near (m : ℕ) (hm : 1 ≤ m) (β : ℝ) : unit (m*β) ≤ exp (L m β + 1/(m:ℝ)^2) := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have w0 := lt_of_lt_of_le (by positivity) (base_pos m β)
  set w := ‖(1:ℂ) - rad m * Complex.exp ((2*π*(m*β) : ℝ)*Complex.I)‖ with hw
  have key : rad m*unit (m*β)^2 ≤ w^2 := by
    unfold unit
    rw [hw,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im]
    generalize rad m = r
    have := sin_sq_add_cos_sq (2*π*(m*β))
    have h2 : (r^2-r)*(sin (2*π*(m*β))^2+cos (2*π*(m*β))^2) = (r^2-r)*1 := by rw [this]
    nlinarith [sq_nonneg (1-r)]
  have r0 : 3/4 ≤ rad m := by
    unfold rad
    have : 1/((m:ℝ)+1)^2 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have r1 : 1 ≤ rad m*(1+1/(m:ℝ)^2)^2 := by
    have e : rad m = 1-1/((m:ℝ)+1)^2 := rfl
    have a : 1/((m:ℝ)+1)^2 ≤ 1/(m:ℝ)^2 := one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
    have b : 1/((m:ℝ)+1)^2 ≤ 1/4 := by linarith
    have c : 0 < 1/((m:ℝ)+1)^2 := by positivity
    rw [e]
    generalize 1/((m:ℝ)+1)^2 = x at *
    generalize 1/(m:ℝ)^2 = y at *
    have : (1-x)*(1+x)^2 ≤ (1-x)*(1+y)^2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have : 0 ≤ x*(1-x-x^2) := mul_nonneg c.le (by nlinarith)
    nlinarith
  have u0 : 0 ≤ unit (m*β) := norm_nonneg _
  have le : unit (m*β) ≤ w*(1+1/(m:ℝ)^2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc unit (m*β)^2 ≤ (rad m*(1+1/(m:ℝ)^2)^2)*unit (m*β)^2 :=
          le_mul_of_one_le_left (sq_nonneg _) r1
      _ = (rad m*unit (m*β)^2)*(1+1/(m:ℝ)^2)^2 := by ring
      _ ≤ w^2*(1+1/(m:ℝ)^2)^2 := mul_le_mul_of_nonneg_right key (sq_nonneg _)
      _ = _ := by ring
  refine le.trans ?_
  rw [exp_add]
  have : exp (L m β) = w := exp_log w0
  rw [this]
  have := add_one_le_exp (1/(m:ℝ)^2)
  exact mul_le_mul_of_nonneg_left (by linarith) w0.le
where
  le_of_sq_le_sq {a b : ℝ} (h : a^2 ≤ b^2) (hb : 0 ≤ b) : a ≤ b := by
    exact (abs_le_of_sq_le_sq' h hb).2

theorem block_of {t : ℝ} {m : ℕ} (h2 : 2 ≤ m) (ht : t*m ≤ 1) : m ∈ blk t (Nat.log 256 m) := by
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,by omega,ht⟩
  · exact Nat.pow_log_le_self 256 (by omega)
  · exact Nat.lt_pow_succ_log_self (by norm_num) m

theorem blk_unique {t : ℝ} {m j : ℕ} (h : m ∈ blk t j) : Nat.log 256 m = j := by
  obtain ⟨a,_⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_Ico.mp a
  have : 0 < 256^j := by positivity
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num,by omega⟩)).mpr ⟨a,b⟩

theorem over_blocks {t : ℝ} (ht : 0 < t) (F : ℕ → ℝ) :
    ∑ m ∈ Icc 2 ⌊1/t⌋₊, F m = ∑ j ∈ range (⌊1/t⌋₊+1), ∑ m ∈ blk t j, F m := by
  set T := ⌊1/t⌋₊ with hT
  have sm (m : ℕ) : m ≤ T ↔ t*m ≤ 1 := by
    rw [hT,Nat.le_floor_iff (by positivity),le_div_iff₀ ht,mul_comm]
  have maps : ∀ m ∈ Icc 2 T, Nat.log 256 m ∈ range (T+1) := by
    intro m hm
    have := (mem_Icc.mp hm).2
    have := Nat.log_le_self 256 m
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun j _ => sum_congr ?_ fun _ _ => rfl
  ext m
  rw [mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩; exact block_of a ((sm m).mp b)
  · intro h
    obtain ⟨_,_,a,b⟩ := mem_blk h
    exact ⟨⟨a,(sm m).mpr b⟩,blk_unique h⟩

/-- The number of points used for the parts of block `j`. -/
irreducible_def grid (j : ℕ) : ℕ := 2^(26*(j+1))

theorem grid_eq (j : ℕ) : (grid j:ℝ) = 2^(26*(j+1)) := by rw [grid]; push_cast; rfl

theorem block_circle {t K : ℝ} (ht : 0 < t) {f : ℕ → ℕ} (j : ℕ)
    (cnt : ∑ m ∈ blk t j, (f m:ℝ) ≤ K*2^j/t)
    (net : ∀ i < grid j, ∑ m ∈ blk t j, (f m:ℝ)*L m (i/grid j) ≤
      ∑ m ∈ blk t j, mean t m*L m (i/grid j) + K/(t*2^j)) (β : ℝ) :
    ∑ m ∈ blk t j, (f m:ℝ)*L m β ≤
      ∑ m ∈ blk t j, mean t m*L m β + (2*K+255)/t*(1/2)^j := by
  obtain ⟨N,hN⟩ : ∃ N, N = grid j := ⟨_,rfl⟩
  rw [← hN] at net
  have Ne : (N:ℝ) = 2^(26*(j+1)) := by rw [hN,grid_eq]
  have N0 : (0:ℝ) < N := by rw [Ne]; positivity
  have Nz : (0:ℤ) < N := by exact_mod_cast N0
  set z := round (β*N) with hz
  set i := (z % (N:ℤ)).toNat with hi
  have iv : (i:ℤ) = z % (N:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ Nz.ne')
  have il : i < N := by
    have := Int.emod_lt_of_pos z Nz; omega
  set γ : ℝ := i/N with hγ
  have near : |β-(γ+((z/(N:ℤ) : ℤ):ℝ))| ≤ 1/(2*N) := by
    have e : γ+((z/(N:ℤ) : ℤ):ℝ) = z/N := by
      have h := Int.emod_add_ediv z (N:ℤ)
      rw [← iv] at h
      have h : (i:ℝ)+N*((z/(N:ℤ) : ℤ):ℝ) = z := by exact_mod_cast h
      rw [hγ,← h]; field_simp; ring
    have : β-z/N = (β*N-z)/N := by field_simp
    rw [e,this,abs_div,abs_of_pos N0,div_le_div_iff₀ N0 (by positivity)]
    have := abs_sub_round (β*N)
    rw [← hz] at this; nlinarith
  have small (m : ℕ) (hm : m ∈ blk t j) : 7*((m:ℝ)+1)^3*(1/(2*N)) ≤ (1/4)^j := by
    obtain ⟨_,a,_⟩ := mem_blk hm
    have a3 : ((m:ℝ)+1)^3 ≤ (2^(24*(j+1))) := by
      refine (pow_le_pow_left₀ (by positivity) a 3).trans (le_of_eq ?_)
      rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul,← pow_mul]; congr 1; ring
    calc _ ≤ 7*(2^(24*(j+1)))*(1/(2*(N:ℝ))) := by gcongr
      _ = (7/8:ℝ)*(1/4)^j := by
        have : (N:ℝ) = 2^(24*(j+1))*(4*4^j) := by
          rw [Ne,show 26*(j+1) = 24*(j+1)+2*(j+1) by ring,pow_add,pow_mul 2 2,pow_succ (2^2)]
          norm_num; ring
        rw [this,one_div_pow]; field_simp; ring
      _ ≤ _ := by have : (0:ℝ) < (1/4)^j := by positivity
                  linarith
  have up (m : ℕ) (hm : m ∈ blk t j) : L m β ≤ L m γ+(1/4)^j := by
    have a := L_close m β (γ+((z/(N:ℤ) : ℤ):ℝ))
    rw [L_period] at a
    have := mul_le_mul_of_nonneg_left near (show 0 ≤ 7*((m:ℝ)+1)^3 by positivity)
    linarith [small m hm]
  have dn (m : ℕ) (hm : m ∈ blk t j) : L m γ ≤ L m β+(1/4)^j := by
    have a := L_close m (γ+((z/(N:ℤ) : ℤ):ℝ)) β
    rw [L_period,abs_sub_comm] at a
    have := mul_le_mul_of_nonneg_left near (show 0 ≤ 7*((m:ℝ)+1)^3 by positivity)
    linarith [small m hm]
  have s1 : ∑ m ∈ blk t j, (f m:ℝ)*L m β ≤
      ∑ m ∈ blk t j, (f m:ℝ)*L m γ + (∑ m ∈ blk t j, (f m:ℝ))*(1/4)^j := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    have := mul_le_mul_of_nonneg_left (up m hm) (Nat.cast_nonneg (α:=ℝ) (f m)); linarith
  have s2 : ∑ m ∈ blk t j, mean t m*L m γ ≤
      ∑ m ∈ blk t j, mean t m*L m β + (∑ m ∈ blk t j, mean t m)*(1/4)^j := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    have := mul_le_mul_of_nonneg_left (dn m hm) (mean_blk ht hm).1.le; linarith
  have s3 := net i il
  rw [← hγ] at s3
  have c1 := mul_le_mul_of_nonneg_right cnt (show (0:ℝ) ≤ (1/4)^j by positivity)
  have c2 := mul_le_mul_of_nonneg_right (mean_total ht j) (show (0:ℝ) ≤ (1/4)^j by positivity)
  have h24 : (1/4:ℝ)^j ≤ (1/2)^j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have e1 : K*2^j/t*(1/4)^j = K/t*(1/2)^j := by
    have : (2:ℝ)^j*(1/4)^j = (1/2)^j := by rw [← mul_pow]; norm_num
    linear_combination K/t*this
  have e2 : K/(t*2^j) = K/t*(1/2)^j := by rw [one_div_pow]; field_simp
  have e3 : 255/t*(1/4)^j ≤ 255/t*(1/2)^j := mul_le_mul_of_nonneg_left h24 (by positivity)
  have e4 : (2*K+255)/t*(1/2)^j = K/t*(1/2)^j+K/t*(1/2)^j+255/t*(1/2)^j := by ring
  rw [e4]; rw [e2] at s3; rw [e1] at c1
  linarith

/-- What holds for a typical cycle type implies the bound on the whole circle. -/
theorem typical {n : ℕ} {t K : ℝ} (ht : 0 < t) (hK : 0 < K) {f : ℕ → ℕ}
    (hf : OPAC038.Profile n f) (one : (f 1:ℝ) ≤ K/t)
    (sq : ∑ m ∈ Icc 1 n, (f m:ℝ)*(1/(m:ℝ)^2) ≤ K/t)
    (cnt : ∀ j < ⌊1/t⌋₊+1, ∑ m ∈ blk t j, (f m:ℝ) ≤ K*2^j/t)
    (net : ∀ j < ⌊1/t⌋₊+1, ∀ i < grid j, ∑ m ∈ blk t j, (f m:ℝ)*L m (i/grid j) ≤
      ∑ m ∈ blk t j, mean t m*L m (i/grid j) + K/(t*2^j)) (β : ℝ) :
    ∏ m ∈ Icc 1 n, unit (m*β)^f m ≤ exp ((6*K+510+(8/c₀+704+4))/t+t*n) := by
  have blockβ (j : ℕ) (hj : j < ⌊1/t⌋₊+1) := block_circle ht j (cnt j hj) (net j hj) β
  -- all parts of moderate size
  have mid : ∑ m ∈ Icc 2 ⌊1/t⌋₊, (f m:ℝ)*L m β ≤ (4*K+510+(8/c₀+704+4))/t := by
    rw [over_blocks ht]
    refine (sum_le_sum fun j hj => blockβ j (mem_range.mp hj)).trans ?_
    rw [sum_add_distrib,← over_blocks ht (fun m => mean t m*L m β),← mul_sum]
    have := mul_le_mul_of_nonneg_left (halves (⌊1/t⌋₊+1)) (show 0 ≤ (2*K+255)/t by positivity)
    have a := mean_sum ht ⌊1/t⌋₊ β
    have e : (4*K+510+(8/c₀+704+4))/t = (8/c₀+704+4)/t+(2*K+255)/t*2 := by ring
    rw [e]; linarith
  -- the product
  have each : ∀ m ∈ Icc 1 n, unit (m*β)^f m ≤ exp ((if m = 1 then (f 1:ℝ) else 0)+
      (if m ∈ Icc 2 ⌊1/t⌋₊ then (f m:ℝ)*L m β else 0)+(f m:ℝ)*(1/(m:ℝ)^2)+t*(m*f m)) := by
    intro m hm
    obtain ⟨m1,_⟩ := mem_Icc.mp hm
    have F0 : (0:ℝ) ≤ f m := Nat.cast_nonneg _
    have a0 : 0 ≤ (f m:ℝ)*(1/(m:ℝ)^2) := by positivity
    have b0 : 0 ≤ t*(m*f m) := by positivity
    have u0 : 0 ≤ unit (m*β) := norm_nonneg _
    have big : unit (m*β)^f m ≤ exp (f m) := by
      refine (pow_le_pow_left₀ u0 (unit_le _) _).trans (le_of_eq ?_)
      rw [← exp_nat_mul,mul_one]
    by_cases c : m = 1
    · subst c
      refine big.trans (exp_le_exp.mpr ?_)
      simp only [if_true,mem_Icc]
      norm_num at *
      linarith
    rw [if_neg c]
    by_cases d : m ∈ Icc 2 ⌊1/t⌋₊
    · rw [if_pos d]
      refine (pow_le_pow_left₀ u0 (unit_near m m1 β) _).trans ?_
      rw [← exp_nat_mul]
      exact exp_le_exp.mpr (by linarith)
    · rw [if_neg d]
      refine big.trans (exp_le_exp.mpr ?_)
      have : ⌊1/t⌋₊ < m := by rw [mem_Icc] at d; omega
      have := (Nat.floor_lt (by positivity)).mp this
      rw [div_lt_iff₀ ht] at this
      have := mul_le_mul_of_nonneg_right this.le F0
      linarith
  refine (prod_le_prod (fun m _ => pow_nonneg (norm_nonneg _) _) each).trans ?_
  rw [← exp_sum]
  refine exp_le_exp.mpr ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum]
  have p1 : ∑ m ∈ Icc 1 n, (if m = 1 then (f 1:ℝ) else 0) ≤ K/t := by
    rw [sum_ite_eq']; split
    · exact one
    · positivity
  have p2 : ∑ m ∈ Icc 1 n, (if m ∈ Icc 2 ⌊1/t⌋₊ then (f m:ℝ)*L m β else 0) =
      ∑ m ∈ Icc 2 ⌊1/t⌋₊, (f m:ℝ)*L m β := by
    rw [← sum_filter]
    refine sum_subset (fun m hm => (mem_filter.mp hm).2) fun m hm hn => ?_
    have : n < m := by
      by_contra c
      exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).1; omega,by omega⟩,hm⟩)
    rw [hf.2.1 m this]; simp
  have p3 : ∑ m ∈ Icc 1 n, ((m:ℝ)*f m) = n := by exact_mod_cast sum_of_profile le_rfl hf
  rw [p2,p3]
  have : (6*K+510+(8/c₀+704+4))/t = K/t+(4*K+510+(8/c₀+704+4))/t+K/t := by ring
  rw [this]; linarith

/-- **The size on the unit circle.** For every `ε > 0` there is a constant `C`
such that all but `ε p(n)` cycle types satisfy the bound at every point. -/
theorem circle {ε : ℝ} (he : 0 < ε) : ∃ (C : ℝ) (n₁ : ℕ), 0 < C ∧ 1 ≤ n₁ ∧ ∀ n ≥ n₁,
    (#{f ∈ rows n | ¬ ∀ β : ℝ, ∏ m ∈ Icc 1 n, unit (m*β)^f m ≤ exp (C*√(n:ℝ))}:ℝ) ≤ ε*p n := by
  obtain ⟨A,a₁,A0,a1,av⟩ := average
  obtain ⟨C,b₁,C0,b1,dv⟩ := deviation
  have al := alpha_pos
  set D : ℝ := 1+64*(A+C)/ε with hD
  have D1 : 1 ≤ D := by rw [hD]; have : 0 < 64*(A+C)/ε := by positivity
                        linarith
  set K : ℝ := 48*(602+D) with hK
  have K0 : 0 < K := by positivity
  have KA : A/K ≤ ε/2048 := by
    rw [div_le_div_iff₀ K0 (by norm_num)]
    have : ε*D = ε+64*(A+C) := by rw [hD]; field_simp
    rw [hK]; nlinarith
  have CD : C*exp (-D) ≤ ε/8 := by
    have : exp (-D) ≤ 1/D := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp D])
    refine (mul_le_mul_of_nonneg_left this C0.le).trans ?_
    rw [mul_one_div,div_le_div_iff₀ (by linarith) (by norm_num)]
    have : ε*D = ε+64*(A+C) := by rw [hD]; field_simp
    nlinarith
  have c0 := c₀_pos
  refine ⟨(6*K+510+(8/c₀+704+4))/alpha+alpha,max a₁ b₁,by positivity,a1.trans (le_max_left _ _),
    fun n hn => ?_⟩
  have av := av n ((le_max_left _ _).trans hn)
  have dv := dv n ((le_max_right _ _).trans hn)
  have np : (1:ℝ) ≤ n := by exact_mod_cast (a1.trans (le_max_left _ _)).trans hn
  have rp := Real.sqrt_pos.mpr (show (0:ℝ) < n by linarith)
  have rs : √(n:ℝ)*√(n:ℝ) = n := Real.mul_self_sqrt (by linarith)
  have final : ((6*K+510+(8/c₀+704+4))/alpha+alpha)*√(n:ℝ) =
      (6*K+510+(8/c₀+704+4))/(alpha/√(n:ℝ))+alpha/√(n:ℝ)*n := by
    generalize (6*K+510+(8/c₀+704+4)) = y
    have : alpha/√(n:ℝ)*n = alpha*√(n:ℝ) := by 
      rw [div_mul_eq_mul_div,div_eq_iff rp.ne',mul_assoc,rs]
    rw [this]; field_simp; ring
  rw [final]
  set t := alpha/√(n:ℝ) with ht
  have t0 : 0 < t := by positivity
  have pn := positive_p n
  set T := ⌊1/t⌋₊+1 with hT
  -- the exceptional sets
  let E1 := (rows n).filter fun f => K/t < f 1
  let E2 := (rows n).filter fun f => K/t < ∑ m ∈ Icc 1 n, (f m:ℝ)*(1/(m:ℝ)^2)
  let E3 (j : ℕ) := (rows n).filter fun f => K*2^j/t < ∑ m ∈ blk t j, (f m:ℝ)
  let E4 (j i : ℕ) := (rows n).filter fun f => ∑ m ∈ blk t j, mean t m*L m (i/grid j) +
    K/(t*2^j) < ∑ m ∈ blk t j, (f m:ℝ)*L m (i/grid j)
  have cover : (rows n).filter (fun f => ¬ ∀ β : ℝ, ∏ m ∈ Icc 1 n, unit (m*β)^f m ≤
      exp ((6*K+510+(8/c₀+704+4))/t+t*n)) ⊆
      E1 ∪ E2 ∪ (range T).biUnion E3 ∪
        (range T).biUnion fun j => (range (grid j)).biUnion (E4 j) := by
    intro f hf
    obtain ⟨hf,bad⟩ := mem_filter.mp hf
    refine by_contra fun no => ?_
    simp only [mem_union,mem_biUnion,mem_range,not_or,not_exists,not_and,E1,E2,E3,E4,mem_filter,
      not_lt] at no
    obtain ⟨⟨⟨c1,c2⟩,c3⟩,c4⟩ := no
    exact bad (typical t0 K0 (CycleWeights.mem.mp hf) (c1 hf) (c2 hf) (fun j hj => c3 j hj hf)
      (fun j hj i hi => c4 j hj i hi hf))
  have q1 : (#E1:ℝ) ≤ ε/8*p n := by
    refine (markov (fun f => (f 1:ℝ)) (fun _ _ => Nat.cast_nonneg _) (by positivity)
      (av 1 le_rfl)).trans ?_
    have m1 := mean_le' t0 (le_refl 1)
    simp only [Nat.cast_one,mul_one] at m1
    calc _ ≤ A*(1/t)*p n/(K/t) := by gcongr
      _ = A/K*p n := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) pn.le
  have q2 : (#E2:ℝ) ≤ ε/8*p n := by
    have ex : ∑ f ∈ rows n, ∑ m ∈ Icc 1 n, (f m:ℝ)*(1/(m:ℝ)^2) ≤ A*(1/t)*p n*2 := by
      rw [sum_comm]
      calc _ ≤ ∑ m ∈ Icc 1 n, A*(1/t)*p n*(1/(m:ℝ)^2) := by
            refine sum_le_sum fun m hm => ?_
            rw [← sum_mul]
            refine mul_le_mul_of_nonneg_right ((av m (mem_Icc.mp hm).1).trans ?_) (by positivity)
            have m1 : (1:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
            have : mean t m ≤ 1/t := (mean_le' t0 (mem_Icc.mp hm).1).trans
              (one_div_le_one_div_of_le t0 (le_mul_of_one_le_right t0.le m1))
            gcongr
        _ ≤ _ := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (recip_sq n) (by positivity)
    refine (markov _ (fun f _ => sum_nonneg fun m _ => by positivity) (by positivity) ex).trans ?_
    calc _ = 2*(A/K)*p n := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) pn.le
  have q3 (j : ℕ) : (#(E3 j):ℝ) ≤ ε/8*p n*(1/2)^j := by
    have ex : ∑ f ∈ rows n, ∑ m ∈ blk t j, (f m:ℝ) ≤ A*(255/t)*p n := by
      rw [sum_comm]
      calc _ ≤ ∑ m ∈ blk t j, A*p n*mean t m := by
            refine sum_le_sum fun m hm => ?_
            have := av m (by have := (mem_blk hm).2.2.1; omega)
            linarith
        _ ≤ A*p n*(255/t) := by
            rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (mean_total t0 j) (by positivity)
        _ = _ := by ring
    refine (markov _ (fun f _ => sum_nonneg fun m _ => Nat.cast_nonneg _) (by positivity) ex).trans ?_
    calc _ = 255*(A/K)*p n*(1/2)^j := by
          rw [one_div_pow]
          have : (0:ℝ) < 2^j := by positivity
          generalize (2:ℝ)^j = y at *
          generalize (p n:ℝ) = z at *
          field_simp; left; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ pn.le) (by positivity)
        linarith
  have q4 (j : ℕ) : ∑ i ∈ range (grid j), (#(E4 j i):ℝ) ≤ ε/8*p n*(1/2)^j := by
    refine (sum_le_sum fun (i:ℕ) _ => dv j ((i:ℝ)/(grid j:ℝ)) K).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    have J := lin_pow j
    have J' : (j:ℝ)+1 ≤ 32^j := J.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
    have g1 : ((grid j:ℕ):ℝ) ≤ exp (26*32^j) := by
      rw [grid_eq]
      calc (2:ℝ)^(26*(j+1)) ≤ exp 1^(26*(j+1)) :=
            pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
        _ = exp (26*((j:ℝ)+1)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := exp_le_exp.mpr (by linarith)
    have g2 : exp (26*32^j)*exp (576*32^j-K*32^j/48) ≤ exp (-D)*(1/2)^j := by
      have h : (exp (-1:ℝ)) ≤ 1/2 := by
        rw [exp_neg,← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
      calc _ = exp (-(D*32^j)) := by rw [← exp_add,hK]; congr 1; ring
        _ ≤ exp (-D+j*(-1)) := by
            refine exp_le_exp.mpr ?_
            have a := mul_le_mul_of_nonneg_left J' (show 0 ≤ D by linarith)
            have b := mul_le_mul_of_nonneg_right D1 (Nat.cast_nonneg (α:=ℝ) j)
            linarith
        _ = exp (-D)*exp (-1)^j := by rw [exp_add,← exp_nat_mul]
        _ ≤ _ := by gcongr
    calc _ ≤ exp (26*32^j)*(C*exp (576*32^j-K*32^j/48)*p n) :=
          mul_le_mul_of_nonneg_right g1 (by positivity)
      _ = C*p n*(exp (26*32^j)*exp (576*32^j-K*32^j/48)) := by ring
      _ ≤ C*p n*(exp (-D)*(1/2)^j) := mul_le_mul_of_nonneg_left g2 (by positivity)
      _ = C*exp (-D)*(p n*(1/2)^j) := by ring
      _ ≤ ε/8*(p n*(1/2)^j) := mul_le_mul_of_nonneg_right CD (by positivity)
      _ = _ := by ring
  have bound : (#(E1 ∪ E2 ∪ (range T).biUnion E3 ∪
        (range T).biUnion fun j => (range (grid j)).biUnion (E4 j)):ℝ) ≤
      #E1+#E2+∑ j ∈ range T, (#(E3 j):ℝ)+∑ j ∈ range T, ∑ i ∈ range (grid j), (#(E4 j i):ℝ) := by
    have h1 := card_union_le (E1 ∪ E2 ∪ (range T).biUnion E3)
      ((range T).biUnion fun j => (range (grid j)).biUnion (E4 j))
    have h2 := card_union_le (E1 ∪ E2) ((range T).biUnion E3)
    have h3 := card_union_le E1 E2
    have h4 : #((range T).biUnion E3) ≤ ∑ j ∈ range T, #(E3 j) := card_biUnion_le
    have h5 : #((range T).biUnion fun j => (range (grid j)).biUnion (E4 j)) ≤
        ∑ j ∈ range T, ∑ i ∈ range (grid j), #(E4 j i) :=
      card_biUnion_le.trans (sum_le_sum fun j _ => card_biUnion_le)
    exact_mod_cast (by omega : _ ≤ #E1+#E2+∑ j ∈ range T, #(E3 j)+
      ∑ j ∈ range T, ∑ i ∈ range (grid j), #(E4 j i))
  have s3 : ∑ j ∈ range T, (#(E3 j):ℝ) ≤ ε/8*p n*2 := by
    refine (sum_le_sum fun j _ => q3 j).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (halves T) (by positivity)
  have s4 : ∑ j ∈ range T, ∑ i ∈ range (grid j), (#(E4 j i):ℝ) ≤ ε/8*p n*2 := by
    refine (sum_le_sum fun j _ => q4 j).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (halves T) (by positivity)
  refine le_trans (Nat.cast_le.mpr (card_le_card cover)) (bound.trans ?_)
  have : 0 < ε*p n := by positivity
  linarith

end SignLaws.Sup
