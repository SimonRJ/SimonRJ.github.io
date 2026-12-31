import SignLaws.Denominators
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A one-sided bound for a double cosine sum

For `r_m = 1 - 1/(m+1)²` the partial sums of `(1/m) log |1 - r_m e^{imθ}|` are
bounded above by a constant which does not depend on `θ` or on the length.
-/
noncomputable section
open Finset Real
namespace SignLaws.Cosum
open SignLaws.Denominators

/-- Abel summation with nonnegative decreasing weights. -/
theorem abel {a w : ℕ → ℝ} {K : ℝ} (q : ℕ) (h0 : ∀ j, 0 ≤ w j) (hw : ∀ j, q ≤ j → w (j+1) ≤ w j)
    (hK : 0 ≤ K) (Y : ℕ) (ha : ∀ Z ≤ Y, ∑ j ∈ Ico q Z, a j ≤ K) :
    ∑ j ∈ Ico q Y, w j * a j ≤ w q * K := by
  have key : ∀ Y, (∀ Z ≤ Y, ∑ j ∈ Ico q Z, a j ≤ K) → q ≤ Y →
      ∑ j ∈ Ico q Y, w j * a j ≤ w Y * ∑ j ∈ Ico q Y, a j + (w q - w Y)*K := by
    intro Y ha hY
    induction Y,hY using Nat.le_induction with
    | base => simp
    | succ Y hY ih =>
      have h := ih fun Z hZ => ha Z (by omega)
      rw [sum_Ico_succ_top hY,sum_Ico_succ_top hY]
      have b := ha (Y+1) le_rfl
      rw [sum_Ico_succ_top hY] at b
      have c := mul_nonneg (sub_nonneg.mpr (hw Y hY)) (sub_nonneg.mpr b)
      linarith
  rcases le_total q Y with h|h
  · refine (key Y ha h).trans ?_
    have := mul_le_mul_of_nonneg_left (ha Y le_rfl) (h0 Y)
    linarith
  · rw [Ico_eq_empty (by omega),sum_empty]; exact mul_nonneg (h0 q) hK

theorem kernel {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1/2) (A Y : ℕ) :
    |∑ j ∈ Ico A Y, cos (2*π*(j*b))| ≤ 1/(2*b) := by
  have s : 2*b ≤ sin (π*b) := by
    have := Real.mul_le_sin (x:=π*b) (by positivity) (by nlinarith [pi_pos])
    have e : 2/π*(π*b) = 2*b := by field_simp; ring
    rwa [e] at this
  rcases le_total A Y with h|h
  · have tel : 2*sin (π*b)*∑ j ∈ Ico A Y, cos (2*π*(j*b)) =
        sin (2*π*(Y*b)-π*b) - sin (2*π*(A*b)-π*b) := by
      induction Y,h using Nat.le_induction with
      | base => simp
      | succ Y h ih =>
        rw [sum_Ico_succ_top h,mul_add,ih]
        have : 2*π*(((Y+1:ℕ):ℝ)*b)-π*b = 2*π*(Y*b)+π*b := by push_cast; ring
        rw [this,sin_add,sin_sub]; ring
    have : |2*sin (π*b)*∑ j ∈ Ico A Y, cos (2*π*(j*b))| ≤ 2 := by
      rw [tel]
      refine (abs_sub _ _).trans ?_
      linarith [abs_sin_le_one (2*π*(Y*b)-π*b),abs_sin_le_one (2*π*(A*b)-π*b)]
    rw [abs_mul,abs_of_pos (by linarith)] at this
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right s (abs_nonneg (∑ j ∈ Ico A Y, cos (2*π*(j*b))))
    linarith
  · rw [Ico_eq_empty (by omega),sum_empty,abs_zero]; positivity

theorem tail {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1/2) {A : ℕ} (hA : 0 < A) (Y : ℕ) :
    ∑ j ∈ Ico A Y, -cos (2*π*(j*b))/j ≤ 1/(2*(A*b)) := by
  have := abel (a:=fun j : ℕ => -cos (2*π*(j*b))) (w:=fun j : ℕ => 1/(j:ℝ)) (K:=1/(2*b)) A
    (fun j => by positivity) (fun j hj => one_div_le_one_div_of_le
      (by exact_mod_cast (by omega : 0 < j)) (by push_cast; linarith)) (by positivity) Y
    (fun Z _ => by
      rw [sum_neg_distrib]; exact (neg_le_abs _).trans (kernel b0 b1 A Z))
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => by ring)) (this.trans (le_of_eq ?_))
  have : (0:ℝ) < A := by exact_mod_cast hA
  field_simp; ring

def c₀ : ℝ := exp (-6)/6
theorem c₀_pos : 0 < c₀ := by unfold c₀; positivity

theorem harmonic_low {q T : ℕ} (hq : 0 < q) (h : q ≤ T) :
    log ((T:ℝ)/q) ≤ ∑ j ∈ Ico q T, 1/(j:ℝ) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  induction T,h using Nat.le_induction with
  | base => simp [q0.ne']
  | succ T h ih =>
    rw [sum_Ico_succ_top h]
    have T0 : (0:ℝ) < T := lt_of_lt_of_le q0 (by exact_mod_cast h)
    have e : ((T+1:ℕ):ℝ)/q = T/q*(1+1/T) := by push_cast; field_simp; ring
    rw [e,log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+1/T by positivity)
    linarith

/-- The one-sided estimate for a cosine sum starting at `q`. -/
theorem one_sided (β : ℝ) {q : ℕ} (hq : 0 < q) (Y : ℕ) :
    ∑ j ∈ Ico q Y, -cos (2*π*(j*β))/j ≤
      if c₀ ≤ q*nd β then 1/(2*(q*nd β)) else 0 := by
  have e (j : ℕ) : cos (2*π*(j*β)) = cos (2*π*(j*nd β)) := by
    have a : cos (2*π*(j*β)) = cos (2*π*(j*(β-round β))) := by
      have : 2*π*(j*β) = 2*π*(j*(β-round β)) + ((j*round β : ℤ):ℝ)*(2*π) := by push_cast; ring
      rw [this,cos_add_int_mul_two_pi]
    rw [a]; unfold nd
    rcases abs_choice (β-round β) with h|h <;> rw [h]
    rw [mul_neg,mul_neg,cos_neg]
  simp_rw [e]
  have b1 : nd β ≤ 1/2 := abs_sub_round β
  have b0 := nd_nonneg β
  generalize nd β = b at *
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  rcases b0.eq_or_lt with h|h
  · rw [← h,mul_zero,if_neg (not_le.mpr c₀_pos)]
    refine sum_nonpos fun j _ => ?_
    simp only [mul_zero,cos_zero]
    rw [neg_div]; have : 0 ≤ 1/(j:ℝ) := by positivity
    linarith
  split_ifs with hc
  · exact tail h b1 hq Y
  · push_neg at hc
    set T := ⌊1/(6*b)⌋₊ + 1 with hT
    have T1 : 1/(6*b) < T := by rw [hT]; exact_mod_cast Nat.lt_floor_add_one _
    have small (j : ℕ) (hj : j < T) : 1/2 ≤ cos (2*π*(j*b)) := by
      have : (j:ℝ) ≤ 1/(6*b) := (Nat.le_floor_iff (by positivity)).mp (by omega)
      rw [le_div_iff₀ (by positivity)] at this
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
        (by nlinarith [pi_pos])
    have six : 6*(q*b) < exp (-6) := by unfold c₀ at hc; linarith
    have qT : q ≤ T := by
      have : (q:ℝ) ≤ 1/(6*b) := by
        rw [le_div_iff₀ (by positivity)]
        have : exp (-6:ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
        linarith
      exact_mod_cast this.trans T1.le
    have neg (Z : ℕ) (hZ : Z ≤ T) : ∑ j ∈ Ico q Z, -cos (2*π*(j*b))/j ≤
        -(1/2*∑ j ∈ Ico q Z, 1/(j:ℝ)) := by
      rw [mul_sum,← sum_neg_distrib]
      refine sum_le_sum fun j hj => ?_
      have := small j (by have := (mem_Ico.mp hj).2; omega)
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 1/(j:ℝ) by positivity)
      rw [neg_div,div_eq_mul_one_div (cos _)]; linarith
    rcases le_total Y T with hY|hY
    · refine (neg Y hY).trans ?_
      have : 0 ≤ ∑ j ∈ Ico q Y, 1/(j:ℝ) := sum_nonneg fun j _ => by positivity
      linarith
    · rw [← sum_Ico_consecutive _ qT hY]
      have a := neg T le_rfl
      have l := harmonic_low hq qT
      have T0 : 0 < T := by omega
      have r := tail h b1 T0 Y
      have r' : 1/(2*(T*b)) ≤ 3 := by
        have : (0:ℝ) < T := by exact_mod_cast T0
        rw [div_lt_iff₀ (by positivity)] at T1
        rw [div_le_iff₀ (by positivity)]; linarith
      have g : 6 ≤ log ((T:ℝ)/q) := by
        rw [le_log_iff_exp_le (by positivity),le_div_iff₀ q0]
        rw [div_lt_iff₀ (by positivity)] at T1
        have : exp 6*exp (-6) = 1 := by rw [← exp_add]; simp
        have E := exp_pos 6
        have : exp 6*(6*(q*b)) < 1 := by
          rw [← this]; exact mul_lt_mul_of_pos_left six E
        have : (exp 6*q)*(6*b) ≤ T*(6*b) := by linarith
        exact le_of_mul_le_mul_right this (by positivity)
      linarith

/-! ### The logarithm -/

def rad (m : ℕ) : ℝ := 1 - 1/((m:ℝ)+1)^2

theorem rad_nonneg (m : ℕ) : 0 ≤ rad m := by
  unfold rad
  have : 1/((m:ℝ)+1)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  linarith
theorem rad_lt (m : ℕ) : rad m < 1 := by
  unfold rad; have : 0 < 1/((m:ℝ)+1)^2 := by positivity
  linarith

def L (m : ℕ) (β : ℝ) : ℝ :=
  log ‖(1:ℂ) - rad m * Complex.exp ((2*π*(m*β) : ℝ)*Complex.I)‖

theorem L_series (m : ℕ) (β : ℝ) :
    HasSum (fun k : ℕ => rad m^k*(-cos (2*π*(k*(m*β)))/k)) (L m β) := by
  set z : ℂ := rad m * Complex.exp ((2*π*(m*β) : ℝ)*Complex.I) with hz
  have nz : ‖z‖ < 1 := by
    rw [hz,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,norm_eq_abs,
      abs_of_nonneg (rad_nonneg m)]
    exact rad_lt m
  have h := (Complex.hasSum_taylorSeries_neg_log nz).mapL Complex.reCLM |>.neg
  have e : -(Complex.reCLM (-Complex.log (1-z))) = L m β := by
    simp only [Complex.reCLM_apply,Complex.neg_re,neg_neg,Complex.log_re]; rfl
  rw [e] at h
  convert h using 2 with k
  have : z^k = ((rad m^k : ℝ):ℂ) * Complex.exp ((2*π*(k*(m*β)) : ℝ)*Complex.I) := by
    rw [hz,mul_pow,← Complex.exp_nat_mul]; push_cast; congr 2; ring
  rw [this,Complex.reCLM_apply,Complex.div_natCast_re,Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  ring

theorem recip_sq (M : ℕ) : ∑ m ∈ Icc 1 M, 1/(m:ℝ)^2 ≤ 2 := by
  have := sum_Ioo_inv_sq_le (α:=ℝ) 0 (M+1)
  have e : Ioo 0 (M+1) = Icc 1 M := by ext x; simp only [mem_Ioo,mem_Icc]; omega
  rw [e] at this
  simp only [one_div]; simpa using this

/-- **The bound for the double sum.** -/
theorem bounded (β : ℝ) (M : ℕ) : ∑ m ∈ Icc 1 M, 1/(m:ℝ)*L m β ≤ 8/c₀+704 := by
  -- one-term bound for the part of the series beyond `m`
  set G : ℕ → ℝ := fun q => if c₀ ≤ q*nd (q*β) then 1/(2*(q*nd (q*β))) else 0 with hG
  have G0 (q : ℕ) : 0 ≤ G q := by
    simp only [hG]; split
    · have := nd_nonneg (q*β); positivity
    · exact le_rfl
  have GT (q : ℕ) : 1/(q:ℝ)*G q = 1/2*term β c₀ q := by
    simp only [hG,term]; split
    · rw [div_mul_div_comm,div_mul_div_comm]; congr 1; ring
    · simp
  have far (m : ℕ) (hm : 0 < m) (Y : ℕ) :
      ∑ k ∈ Ico m Y, rad m^k*(-cos (2*π*(k*(m*β)))/k) ≤ G m := by
    refine (abel (w:=fun k => rad m^k) m (fun j => pow_nonneg (rad_nonneg m) _)
      (fun j _ => pow_le_pow_of_le_one (rad_nonneg m) (rad_lt m).le (by omega)) (G0 m) Y
      (fun Z _ => one_sided (m*β) hm Z)).trans ?_
    exact mul_le_of_le_one_left (G0 m) (pow_le_one₀ (rad_nonneg m) (rad_lt m).le)
  have split (m : ℕ) (hm : 0 < m) : L m β ≤
      ∑ k ∈ Ico 1 m, rad m^k*(-cos (2*π*(k*(m*β)))/k) + G m := by
    refine le_of_tendsto (L_series m β).tendsto_sum_nat
      (Filter.eventually_atTop.mpr ⟨m,fun Y hY => ?_⟩)
    rw [range_eq_Ico,← sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ Y),
      ← sum_Ico_consecutive _ (by omega : 1 ≤ m) hY]
    simp only [Nat.Ico_zero_eq_range,range_one,sum_singleton,Nat.cast_zero,div_zero,mul_zero,
      zero_add]
    exact add_le_add_left (far m hm Y) _
  -- removing the weights in the first part
  have near (m : ℕ) (hm : 0 < m) : 1/(m:ℝ)*∑ k ∈ Ico 1 m, rad m^k*(-cos (2*π*(k*(m*β)))/k) ≤
      ∑ k ∈ Ico 1 m, 1/(k:ℝ)*(-cos (2*π*(m*(k*β)))/m) + 1/(m:ℝ)^2 := by
    have m0 : (0:ℝ) < m := by exact_mod_cast hm
    have each : ∀ k ∈ Ico 1 m, 1/(m:ℝ)*(rad m^k*(-cos (2*π*(k*(m*β)))/k)) ≤
        1/(k:ℝ)*(-cos (2*π*(m*(k*β)))/m) + 1/(m:ℝ)*(1/((m:ℝ)+1)^2) := by
      intro k hk
      have k0 : (0:ℝ) < k := by exact_mod_cast (mem_Ico.mp hk).1
      have b : 1 - k*(1/((m:ℝ)+1)^2) ≤ rad m^k := by
        have := one_add_mul_le_pow (a:=-(1/((m:ℝ)+1)^2)) (by
          have : 1/((m:ℝ)+1)^2 ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          linarith) k
        have e : (1 + -(1/((m:ℝ)+1)^2)) = rad m := by unfold rad; ring
        rw [e] at this; linarith
      have b' : rad m^k ≤ 1 := pow_le_one₀ (rad_nonneg m) (rad_lt m).le
      have eq : 2*π*(k*(m*β)) = 2*π*(m*(k*β)) := by ring
      rw [eq]
      have c1 := cos_le_one (2*π*(m*(k*β)))
      generalize cos (2*π*(m*(k*β))) = x at *
      have : (1-rad m^k)*x ≤ k*(1/((m:ℝ)+1)^2) := by
        have := mul_le_mul_of_nonneg_left c1 (sub_nonneg.mpr b')
        linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1/((m:ℝ)*k) by positivity)
      have l : 1/(m:ℝ)*(rad m^k*(-x/k)) = 1/(k:ℝ)*(-x/m) + 1/((m:ℝ)*k)*((1-rad m^k)*x) := by
        field_simp; ring
      have r : 1/((m:ℝ)*k)*(k*(1/((m:ℝ)+1)^2)) = 1/(m:ℝ)*(1/((m:ℝ)+1)^2) := by
        field_simp; ring
      rw [l]; linarith
    rw [mul_sum]
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico]
    have : ((m-1:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have : ((m-1:ℕ):ℝ)*(1/(m:ℝ)*(1/((m:ℝ)+1)^2)) ≤ 1/(m:ℝ)^2 := by
      calc _ ≤ m*(1/(m:ℝ)*(1/((m:ℝ)+1)^2)) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1/((m:ℝ)+1)^2 := by field_simp
        _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
    linarith
  have swap : ∑ m ∈ Icc 1 M, ∑ k ∈ Ico 1 m, 1/(k:ℝ)*(-cos (2*π*(m*(k*β)))/m) =
      ∑ k ∈ Icc 1 M, 1/(k:ℝ)*∑ m ∈ Ico (k+1) (M+1), -cos (2*π*(m*(k*β)))/m := by
    simp_rw [mul_sum]
    refine sum_comm' fun m k => ?_
    simp only [mem_Icc,mem_Ico]; omega
  have second (k : ℕ) (hk : k ∈ Icc 1 M) :
      1/(k:ℝ)*∑ m ∈ Ico (k+1) (M+1), -cos (2*π*(m*(k*β)))/m ≤
        1/(k:ℝ)*G k + 1/(k:ℝ)^2 := by
    obtain ⟨k1,k2⟩ := mem_Icc.mp hk
    have h := one_sided (k*β) (q:=k) (by omega) (M+1)
    rw [sum_eq_sum_Ico_succ_bot (by omega)] at h
    have k0 : (0:ℝ) < k := by exact_mod_cast k1
    have c1 : -(1/(k:ℝ)) ≤ -cos (2*π*(k*(k*β)))/k := by
      rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right (cos_le_one _) k0.le)
    have : ∑ m ∈ Ico (k+1) (M+1), -cos (2*π*(m*(k*β)))/m ≤ G k + 1/(k:ℝ) := by
      simp only [hG]; linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1/(k:ℝ) by positivity)
    refine this.trans (le_of_eq ?_)
    rw [mul_add,div_mul_div_comm,one_mul,sq]
  calc _ ≤ ∑ m ∈ Icc 1 M, (∑ k ∈ Ico 1 m, 1/(k:ℝ)*(-cos (2*π*(m*(k*β)))/m) + 1/(m:ℝ)^2 +
          1/(m:ℝ)*G m) := by
        refine sum_le_sum fun m hm => ?_
        have m1 := (mem_Icc.mp hm).1
        have := mul_le_mul_of_nonneg_left (split m m1) (show 0 ≤ 1/(m:ℝ) by positivity)
        have := near m m1
        linarith
    _ ≤ (∑ k ∈ Icc 1 M, (1/(k:ℝ)*G k + 1/(k:ℝ)^2)) + ∑ m ∈ Icc 1 M, 1/(m:ℝ)^2 +
          ∑ m ∈ Icc 1 M, 1/(m:ℝ)*G m := by
        rw [sum_add_distrib,sum_add_distrib,swap]
        gcongr with k hk
        exact second k hk
    _ = ∑ q ∈ Icc 1 M, term β c₀ q + 2*∑ m ∈ Icc 1 M, 1/(m:ℝ)^2 := by
        simp_rw [GT]; rw [sum_add_distrib,← mul_sum]; ring
    _ ≤ _ := by linarith [total β c₀_pos M,recip_sq M]

end SignLaws.Cosum
