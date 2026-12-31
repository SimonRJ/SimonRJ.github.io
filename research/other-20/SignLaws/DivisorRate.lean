import AsymptoticScale
import AsymptoticDivisor
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The mean order of the divisor sum with an error term

The sum of `σ(1), …, σ(m)` differs from `(π²/6) m²/2` by at most a constant
times `m (1 + log m)`. Together with Euler's recursion this gives a relation
between the partition numbers and their second sums, with an explicit error.
-/
noncomputable section
open Topology Filter Real Finset
namespace SignLaws.Line
open OPAC038 OPAC038.Limit OPAC038.Singletons OPAC038.Moment

theorem tri_near (m k : ℕ) (hk : 0 < k) :
    |(tri (m/k):ℝ) - (m:ℝ)^2/2*(1/(k:ℝ)^2)| ≤ (m:ℝ)/2*(1/k) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have a : ((m/k:ℕ):ℝ) ≤ m/k := Nat.cast_div_le
  have b : (m:ℝ)/k - 1 ≤ ((m/k:ℕ):ℝ) := by
    have := Nat.lt_floor_add_one ((m:ℝ)/k)
    rw [Nat.floor_div_natCast,Nat.floor_natCast] at this
    linarith
  have t := tri_real (m/k)
  have q0 : (0:ℝ) ≤ ((m/k:ℕ):ℝ) := Nat.cast_nonneg _
  have e : (m:ℝ)^2/2*(1/(k:ℝ)^2) = ((m:ℝ)/k)^2/2 := by ring
  have e' : (m:ℝ)/2*(1/k) = ((m:ℝ)/k)/2 := by ring
  rw [e,e']
  generalize ((m/k:ℕ):ℝ) = q at *
  generalize (m:ℝ)/k = x at *
  have t' : (tri (m/k):ℝ) = q*(q+1)/2 := by linarith
  rw [t',abs_le]
  constructor <;> nlinarith

theorem basel_tail (m : ℕ) (hm : 0 < m) :
    0 ≤ π^2/6 - ∑ k ∈ range (m+1), 1/(k:ℝ)^2 ∧
      π^2/6 - ∑ k ∈ range (m+1), 1/(k:ℝ)^2 ≤ 1/m := by
  have h := hasSum_zeta_two
  constructor
  · have := sum_le_hasSum (range (m+1)) (fun k _ => by positivity) h
    linarith
  · have := h.tendsto_sum_nat
    refine sub_le_iff_le_add.mpr (le_of_tendsto this ?_)
    filter_upwards [eventually_gt_atTop m] with N hN
    have s := sum_Ioc_inv_sq_le_sub (α:=ℝ) (k:=m) (n:=N) hm.ne' hN.le
    have d : ∑ k ∈ range N, 1/(k:ℝ)^2 ≤
        ∑ k ∈ range (m+1), 1/(k:ℝ)^2 + ∑ k ∈ Ioc m N, ((k:ℝ)^2)⁻¹ := by
      have : range N ⊆ range (m+1) ∪ Ioc m N := by
        intro i hi
        rw [mem_range] at hi
        rw [mem_union,mem_range,mem_Ioc]
        omega
      refine (sum_le_sum_of_subset_of_nonneg this fun _ _ _ => by positivity).trans ?_
      have u := sum_union_inter (s₁:=range (m+1)) (s₂:=Ioc m N) (f:=fun k : ℕ => 1/(k:ℝ)^2)
      have z : 0 ≤ ∑ k ∈ range (m+1) ∩ Ioc m N, 1/(k:ℝ)^2 := sum_nonneg fun _ _ => by positivity
      simp only [one_div] at z u ⊢
      linarith
    have : (0:ℝ) ≤ (N:ℝ)⁻¹ := by positivity
    rw [one_div]
    linarith

theorem sigma_near (m : ℕ) :
    |(total m Moment.sigma : ℝ) - alpha^2 * tri m| ≤ 3*m*(1+log m) := by
  rcases Nat.eq_zero_or_pos m with h|hm
  · subst h; simp [total,tri]
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have al : alpha^2 = π^2/6 := by
    rw [alpha,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  obtain ⟨b0,b1⟩ := basel_tail m hm
  have har : ∑ k ∈ range (m+1), 1/(k:ℝ) ≤ 1 + log m := by
    have h := harmonic_le_one_add_log m
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    refine le_trans (le_of_eq ?_) h
    rw [range_eq_Ico,sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero,div_zero,zero_add,one_div]
    rfl
  have main : |(∑ k ∈ range (m+1), (tri (m/k):ℝ)) -
      ∑ k ∈ range (m+1), (m:ℝ)^2/2*(1/(k:ℝ)^2)| ≤ (m:ℝ)/2*(1+log m) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum (g:=fun k : ℕ => (m:ℝ)/2*(1/k)) fun k _ => ?_) ?_
    · rcases Nat.eq_zero_or_pos k with h|h
      · subst h; simp [tri,total]
      · exact tri_near m k h
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left har (by positivity)
  rw [Divisor.«prefix»,total_to_range _ (by simp [tri,total])]
  rw [← mul_sum] at main
  have t := tri_real m
  have pi4 : π^2/6 ≤ 8/3 := by nlinarith [pi_le_four,pi_pos]
  have lg : 0 ≤ log m := log_nonneg m1
  have c : (m:ℝ)^2/2*(π^2/6 - ∑ k ∈ range (m+1), 1/(k:ℝ)^2) ≤ m/2 := by
    calc _ ≤ (m:ℝ)^2/2*(1/m) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = m/2 := by field_simp; ring
  have c0 : 0 ≤ (m:ℝ)^2/2*(π^2/6 - ∑ k ∈ range (m+1), 1/(k:ℝ)^2) :=
    mul_nonneg (by positivity) b0
  have t' : (tri m:ℝ) = (m:ℝ)*(m+1)/2 := by linarith
  rw [al,t']
  have pp : 0 ≤ π^2/6 := by positivity
  have pm : π^2/6*m ≤ 8/3*m := mul_le_mul_of_nonneg_right pi4 mp.le
  have lm : 0 ≤ (m:ℝ)*log m := mul_nonneg mp.le lg
  have pm0 : 0 ≤ π^2/6*m := mul_nonneg pp mp.le
  rw [abs_le] at main ⊢
  obtain ⟨x,y⟩ := main
  constructor <;> nlinarith

/-- Euler's recursion compares `n p(n)` with the second sum of the partition numbers. -/
theorem euler_near : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
    |(n+1:ℝ) * p (n+1) - alpha^2 * S (n+1)| ≤ K * √√(n+1:ℝ) * cum n := by
  refine ⟨15,by norm_num,fun n => ?_⟩
  have hs : (1:ℝ) ≤ √√(n+1:ℝ) := by
    rw [Real.one_le_sqrt,Real.one_le_sqrt]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  set c : ℝ := 15 * √√(n+1:ℝ) with hc
  have quart : √√(n+1:ℝ)^4 = n+1 := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have dev (j : ℕ) (hj : j ≤ n+1) :
      |(total j Moment.sigma : ℝ) - alpha^2 * tri j| ≤ c * j := by
    refine (sigma_near j).trans ?_
    rcases Nat.eq_zero_or_pos j with h|h
    · subst h; simp
    have jp : (0:ℝ) < j := by exact_mod_cast h
    have l : log j ≤ 4 * √√(n+1:ℝ) := by
      have a : log j ≤ log (n+1:ℝ) := log_le_log jp (by exact_mod_cast hj)
      have b : log (n+1:ℝ) = 4 * log (√√(n+1:ℝ)) := by
        nth_rewrite 1 [← quart]
        rw [log_pow]; norm_num
      have d := log_le_sub_one_of_pos (show 0 < √√(n+1:ℝ) by linarith)
      linarith
    have : 3*(1+log j) ≤ c := by rw [hc]; linarith
    nlinarith
  -- Abel summation with the decreasing weights `p (n+1-j)`
  have aux (w : ℕ → ℝ) (dec : ∀ i, w (i+1) ≤ w i) (m : ℕ) (wm : 0 ≤ w m) (g : ℕ → ℝ)
      (h : ∀ j ≤ m, ∑ i ∈ range j, g i ≤ 0) : ∑ i ∈ range m, g i * w i ≤ 0 := by
    have key : ∀ m', m' ≤ m → ∑ i ∈ range m', g i * w i ≤ (∑ i ∈ range m', g i) * w m' := by
      intro m' hm'
      induction m' with
      | zero => simp
      | succ m' ih =>
        rw [sum_range_succ,sum_range_succ]
        have a := ih (by omega)
        have b := h (m'+1) hm'
        rw [sum_range_succ] at b
        have d := mul_le_mul_of_nonpos_left (dec m') b
        linarith
    exact (key m le_rfl).trans (mul_nonpos_of_nonpos_of_nonneg (h m le_rfl) wm)
  have tot (f : ℕ → ℕ) (j : ℕ) : (total j f : ℝ) = ∑ i ∈ range j, (f (i+1):ℝ) := by
    induction j with
    | zero => simp [total]
    | succ j ih => rw [total,Nat.cast_add,ih,sum_range_succ]
  let w : ℕ → ℝ := fun i => p (n+1-(i+1))
  have dec (i : ℕ) : w (i+1) ≤ w i := by
    simp only [w]; exact_mod_cast p_mono (by omega)
  have cumsum : (cum n:ℝ) = ∑ i ∈ range (n+1), w i := by
    rw [cum,Nat.cast_add,tot,sum_range_succ' ]
    simp only [w]
    rw [add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [show n+1-(i+1+1) = n-(i+1) by omega]
  have eu : (n+1:ℝ) * p (n+1) = ∑ i ∈ range (n+1), (sigma (i+1):ℝ) * w i := by
    have := Euler.euler (n+1)
    have h : (((n+1)*p (n+1):ℕ):ℝ) = (n+1:ℝ) * p (n+1) := by push_cast; ring
    rw [← h,this,tot]
    exact sum_congr rfl fun i _ => by simp only [w]; push_cast; rfl
  have es : (S (n+1):ℝ) = ∑ i ∈ range (n+1), ((i+1:ℕ):ℝ) * w i := by
    rw [S,tot]
    exact sum_congr rfl fun i _ => by simp only [w]; push_cast; rfl
  have partial1 (j : ℕ) (hj : j ≤ n+1) :
      ∑ i ∈ range j, ((sigma (i+1):ℝ) - alpha^2*((i+1:ℕ):ℝ)) =
        (total j Moment.sigma : ℝ) - alpha^2 * tri j := by
    rw [sum_sub_distrib,← mul_sum,tot,tri,tot]
  have up := aux w dec (n+1) (Nat.cast_nonneg _)
    (fun i => ((sigma (i+1):ℝ) - alpha^2*((i+1:ℕ):ℝ)) - c) (fun j hj => by
      rw [sum_sub_distrib,partial1 j hj]
      have := (abs_le.mp (dev j hj)).2
      simp only [sum_const,card_range,nsmul_eq_mul]
      linarith)
  have lo := aux w dec (n+1) (Nat.cast_nonneg _)
    (fun i => -((sigma (i+1):ℝ) - alpha^2*((i+1:ℕ):ℝ)) - c) (fun j hj => by
      rw [sum_sub_distrib,sum_neg_distrib,partial1 j hj]
      have := (abs_le.mp (dev j hj)).1
      simp only [sum_const,card_range,nsmul_eq_mul]
      linarith)
  have ex : ∑ i ∈ range (n+1), ((sigma (i+1):ℝ) - alpha^2*((i+1:ℕ):ℝ)) * w i =
      (n+1:ℝ) * p (n+1) - alpha^2 * S (n+1) := by
    rw [eu,es,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have up' : (∑ i ∈ range (n+1), ((sigma (i+1):ℝ) - alpha^2*((i+1:ℕ):ℝ)) * w i) -
      c * ∑ i ∈ range (n+1), w i ≤ 0 := by
    refine le_trans (le_of_eq ?_) up
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have lo' : -(∑ i ∈ range (n+1), ((sigma (i+1):ℝ) - alpha^2*((i+1:ℕ):ℝ)) * w i) -
      c * ∑ i ∈ range (n+1), w i ≤ 0 := by
    refine le_trans (le_of_eq ?_) lo
    rw [mul_sum,← sum_neg_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [ex,← cumsum] at up' lo'
  rw [abs_le]
  constructor <;> linarith

end SignLaws.Line
