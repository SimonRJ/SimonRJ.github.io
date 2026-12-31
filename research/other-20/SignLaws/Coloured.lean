import SignLaws.CountLaw
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Partitions in several colours

The numbers of partitions in `c` colours are the coefficients of the `c`-th power of the
partition series. They satisfy the growth law with the constant multiplied by the square root
of `c`.
-/
noncomputable section
open Filter Topology Real Finset
namespace SignLaws.Growth
open OPAC038 OPAC038.Limit OPAC038.Moment OPAC038.Singletons
open PowerSeries (coeff mk X coeff_mk coeff_mul)

abbrev Ser := PowerSeries ℕ

/-- The generating series of the partition numbers. -/
def part : Ser := mk p
/-- The number of partitions of `n` in `c` colours. -/
def coloured (c n : ℕ) : ℕ := coeff ℕ n (part^c)

theorem total_coeff (f g : ℕ → ℕ) (h : f 0 = 0) (n : ℕ) :
    total n (fun j => f j * g (n-j)) = coeff ℕ n (mk f * mk g) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  have t (F : ℕ → ℕ) (h : F 0 = 0) (n : ℕ) : total n F = ∑ i ∈ range (n+1), F i := by
    induction n with
    | zero => simp [total,h]
    | succ n ih => rw [total,ih,sum_range_succ _ (n+1)]
  exact t _ (by simp [h]) n

theorem acc_coeff (q : ℕ → ℕ) (n : ℕ) : acc q n = coeff ℕ n (mk (fun _ => 1) * mk q) := by
  induction n with
  | zero => simp [acc,total,coeff_mul]
  | succ n ih =>
    rw [acc_step,ih,coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_succ]
    simp

theorem mk_coeff (f : Ser) : mk (fun n => coeff ℕ n f) = f := by ext; simp

theorem X_derivative (f : Ser) (n : ℕ) :
    coeff ℕ n (X * PowerSeries.derivative ℕ f) = n * coeff ℕ n f := by
  cases n with
  | zero => simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative]; push_cast; ring

theorem sigma_zero : sigma 0 = 0 := rfl

theorem euler_part : X * PowerSeries.derivative ℕ part = mk sigma * part := by
  ext n
  rw [X_derivative,part,← total_coeff _ _ sigma_zero,coeff_mk]
  exact Euler.euler n

theorem euler_pow (c : ℕ) :
    X * PowerSeries.derivative ℕ (part^c) = (c:Ser) * (mk sigma * part^c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,mul_left_comm,euler_part,
      mul_left_comm X part,ih]
    push_cast
    ring

theorem coloured_euler (c n : ℕ) :
    n * coloured c n = c * total n (fun j => sigma j * coloured c (n-j)) := by
  have h := congrArg (coeff ℕ n) (euler_pow c)
  rw [X_derivative,← nsmul_eq_mul,map_nsmul,smul_eq_mul] at h
  rw [total_coeff _ _ sigma_zero]
  unfold coloured
  rw [mk_coeff]
  exact h

theorem coloured_one (n : ℕ) : coloured 1 n = p n := by
  unfold coloured part; rw [pow_one,coeff_mk]

theorem coloured_succ (c n : ℕ) :
    coloured (c+1) n = ∑ m ∈ range (n+1), p m * coloured c (n-m) := by
  unfold coloured
  rw [pow_succ',coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [part,coeff_mk]

theorem acc_succ (c n : ℕ) :
    acc (coloured (c+1)) n = ∑ m ∈ range (n+1), acc p m * coloured c (n-m) := by
  have e : mk (acc p) = mk (fun _ => 1) * part := by
    ext n; rw [coeff_mk,acc_coeff]; rfl
  rw [acc_coeff]
  unfold coloured
  rw [mk_coeff,pow_succ',← mul_assoc,← e,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]

theorem coloured_zero (c : ℕ) : coloured c 0 = 1 := by
  unfold coloured
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,part,coeff_mk]
  exact one_pow c

theorem coloured_mono (c : ℕ) : Monotone (coloured (c+1)) := by
  induction c with
  | zero => intro a b h; rw [coloured_one,coloured_one]; exact p_mono h
  | succ c ih =>
    apply monotone_nat_of_le_succ
    intro n
    rw [coloured_succ,coloured_succ,sum_range_succ _ (n+1)]
    refine le_trans (sum_le_sum fun m hm => Nat.mul_le_mul_left _ (ih (?_ : _ ≤ n+1-m)))
      (Nat.le_add_right _ _)
    omega

theorem acc_le (c n : ℕ) : acc (coloured c) n ≤ acc (coloured (c+1)) n := by
  have h (m : ℕ) : coloured c m ≤ coloured (c+1) m := by
    rw [coloured_succ]
    refine le_trans ?_ (single_le_sum (f:=fun i => p i * coloured c (m-i))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr m.succ_pos))
    exact Nat.le_mul_of_pos_left _ (by exact_mod_cast positive_p 0)
  unfold acc
  exact add_le_add (h n) (total_le n fun i _ => h _)

theorem coloured_small (c : ℕ) : Tendsto
    (fun n => (coloured (c+1) n:ℝ) / (acc (coloured (c+1)) n:ℝ)) atTop (𝓝 0) := by
  have pa (q : ℕ → ℕ) (h : 0 < q 0) (m : Monotone q) (n : ℕ) : 0 < (acc q n:ℝ) := by
    exact_mod_cast (h.trans_le (m (Nat.zero_le n))).trans_le (Nat.le_add_right _ _)
  have one : Tendsto (fun n => (p n:ℝ) / (acc p n:ℝ)) atTop (𝓝 0) := p_cum_small
  induction c with
  | zero =>
    have e : coloured (0+1) = p := funext coloured_one
    rw [e]; exact one
  | succ c ih =>
    have pc := pa (coloured (c+1)) (by rw [coloured_zero]; exact one_pos) (coloured_mono c)
    have pd := pa (coloured (c+1+1)) (by rw [coloured_zero]; exact one_pos) (coloured_mono (c+1))
    have pp := pa p (by exact_mod_cast positive_p 0) (fun _ _ h => p_mono h)
    apply tendsto_order.2
    refine ⟨fun x hx => Eventually.of_forall fun n => hx.trans_le (by positivity),?_⟩
    intro ε he
    obtain ⟨M,hM⟩ := eventually_atTop.1 (one.eventually (gt_mem_nhds (half_pos he)))
    let K : ℝ := ∑ m ∈ range M, (p m:ℝ)
    have hK : 0 ≤ K := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have δ : 0 < ε/2/(K+1) := by positivity
    filter_upwards [ih.eventually (gt_mem_nhds δ),eventually_ge_atTop M] with n hn hMn
    rw [div_lt_iff₀ (pd n)]
    rw [div_lt_iff₀ (pc n)] at hn
    have split (m : ℕ) (_ : m ∈ range (n+1)) :
        (p m:ℝ) * coloured (c+1) (n-m) ≤ ε/2 * ((acc p m:ℝ) * coloured (c+1) (n-m)) +
          (if m < M then (p m:ℝ) else 0) * coloured (c+1) n := by
      by_cases h : m < M
      · rw [if_pos h]
        have : (coloured (c+1) (n-m):ℝ) ≤ coloured (c+1) n := by
          exact_mod_cast coloured_mono c (Nat.sub_le _ _)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α:=ℝ) (p m))
        have : 0 ≤ ε/2 * ((acc p m:ℝ) * coloured (c+1) (n-m)) := by positivity
        linarith
      · rw [if_neg h,zero_mul,add_zero,← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ (pp m)).mp (hM m (by omega))).le
          (Nat.cast_nonneg _)
    have s := sum_le_sum split
    rw [sum_add_distrib,← mul_sum,← sum_mul,← sum_filter] at s
    have sub : ∑ m ∈ (range (n+1)).filter (· < M), (p m:ℝ) ≤ K :=
      sum_le_sum_of_subset_of_nonneg (fun m hm => mem_range.mpr (mem_filter.mp hm).2)
        fun _ _ _ => Nat.cast_nonneg _
    have e1 : (coloured (c+1+1) n:ℝ) = ∑ m ∈ range (n+1), (p m:ℝ) * coloured (c+1) (n-m) := by
      rw [coloured_succ]; push_cast; rfl
    have e2 : (acc (coloured (c+1+1)) n:ℝ) =
        ∑ m ∈ range (n+1), (acc p m:ℝ) * coloured (c+1) (n-m) := by
      rw [acc_succ]; push_cast; rfl
    rw [← e1,← e2] at s
    have t := mul_le_mul_of_nonneg_right sub (Nat.cast_nonneg (α:=ℝ) (coloured (c+1) n))
    have u : K * coloured (c+1) n ≤ K * (ε/2/(K+1) * acc (coloured (c+1)) n) :=
      mul_le_mul_of_nonneg_left hn.le hK
    have v : (acc (coloured (c+1)) n:ℝ) ≤ acc (coloured (c+1+1)) n := by
      exact_mod_cast acc_le (c+1) n
    have w : K * (ε/2/(K+1) * acc (coloured (c+1)) n) < ε/2 * acc (coloured (c+1)) n := by
      rw [← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ (pc n)
      rw [mul_div_assoc',div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left v (half_pos he).le]

/-- The growth law of the numbers of partitions in `c` colours. -/
theorem coloured_law {c : ℕ} (hc : 0 < c) : Law c (coloured c) := by
  obtain ⟨c,rfl⟩ : ∃ d, c = d+1 := ⟨c-1,by omega⟩
  exact ⟨hc,by rw [coloured_zero]; exact one_pos,coloured_mono c,coloured_euler _,
    coloured_small c⟩

end SignLaws.Growth
