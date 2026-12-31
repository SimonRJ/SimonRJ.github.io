import SignLaws.LongGap
import SignLaws.LongIrr

/-!
# The size of the hook weights

The logarithm of the weight of a hook is a difference of two potentials. For almost all
partitions it is close to the mean value.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical Nat
namespace SignLaws.Long
open OPAC038 OPAC038.Tilt.ExactDegree

/-- The potential of a bead set. -/
def pot (B : Finset ℕ) (z : ℕ) : ℝ := log (z ! : ℝ) - ∑ y ∈ B, lg z y

/-- The mean potential. -/
def mpot (n L z : ℕ) : ℝ := log (z ! : ℝ) - ∑ y ∈ range (2*n), occ n L y * lg z y

theorem pot_dev (n L : ℕ) (B : Finset ℕ) (z : ℕ) : pot B z = mpot n L z - dev n L (lg z) B := by
  unfold pot mpot dev; ring

theorem hook_size {B : Finset ℕ} {k x : ℕ} (hk : 0 < k) (hx : x ∈ B) (hkx : k ≤ x)
    (h : x-k ∉ B) : hook B k x ≠ 0 ∧ log |hook B k x| = pot B x - pot B (x-k) - log k := by
  have cast : ((x-k:ℕ):ℝ) = x-k := Nat.cast_sub hkx
  have ne1 (y : ℕ) (hy : y ∈ B.erase x) : (x:ℝ)-k-y ≠ 0 := by
    rw [← cast,sub_ne_zero]
    exact fun e => h (by have : x-k = y := by exact_mod_cast e
                         rw [this]; exact mem_of_mem_erase hy)
  have ne2 (y : ℕ) (hy : y ∈ B.erase x) : (x:ℝ)-y ≠ 0 := by
    rw [sub_ne_zero]
    exact fun e => ne_of_mem_erase hy (by exact_mod_cast e.symm)
  have d0 : (x.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast fun e => (not_lt.mpr hkx) (Nat.descFactorial_eq_zero_iff_lt.mp e)
  have p0 : ∏ y ∈ B.erase x, ((x:ℝ)-k-y)/((x:ℝ)-y) ≠ 0 :=
    prod_ne_zero_iff.mpr fun y hy => div_ne_zero (ne1 y hy) (ne2 y hy)
  refine ⟨mul_ne_zero d0 p0,?_⟩
  unfold hook
  rw [log_abs,log_mul d0 p0,log_prod _ _ fun y hy => div_ne_zero (ne1 y hy) (ne2 y hy)]
  rw [sum_congr rfl fun y hy => log_div (ne1 y hy) (ne2 y hy),sum_sub_distrib]
  have f1 : log (x.descFactorial k : ℝ) = log (x ! : ℝ) - log ((x-k)! : ℝ) := by
    have : ((x-k)! : ℝ)*x.descFactorial k = x ! := by
      exact_mod_cast Nat.factorial_mul_descFactorial hkx
    rw [← this,log_mul (by exact_mod_cast (Nat.factorial_pos _).ne') d0]; ring
  have s1 : ∑ y ∈ B, lg x y = ∑ y ∈ B.erase x, log ((x:ℝ)-y) := by
    rw [← add_sum_erase B _ hx]; simp [lg]
  have s2 : ∑ y ∈ B, lg (x-k) y = log k + ∑ y ∈ B.erase x, log ((x:ℝ)-k-y) := by
    rw [← add_sum_erase B _ hx]
    unfold lg
    rw [cast]
    congr 1
    rw [← log_neg_eq_log]; congr 1; ring
  unfold pot
  rw [f1,s1,s2]; ring

theorem hook_zero {B : Finset ℕ} {k x : ℕ} (hk : 0 < k) (h : x < k ∨ x-k ∈ B) :
    hook B k x = 0 := by
  unfold hook
  by_cases hkx : x < k
  · rw [Nat.descFactorial_of_lt hkx]; simp
  · have h := h.resolve_left hkx
    have hkx := not_lt.mp hkx
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨by omega,h⟩) ?_)
    rw [Nat.cast_sub hkx,sub_self,zero_div]

theorem abel (a b : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    ∑ y ∈ range N, a y*(b y - b (y+1)) =
      a 0*b 0 - a (N-1)*b N - ∑ y ∈ Ico 1 N, (a (y-1) - a y)*b y := by
  induction N, hN using Nat.le_induction with
  | base => simp; ring
  | succ N hN ih =>
    rw [sum_range_succ,ih,sum_Ico_succ_top hN,Nat.add_sub_cancel]; ring

theorem G_range (L n l : ℕ) (hL : 0 < L) :
    G L n ((l:ℤ)-n) = ∑ y ∈ Ico 1 (2*n), (occ n L (y-1) - occ n L y)*lg l y := by
  unfold G
  symm
  refine sum_nbij' (fun y : ℕ => (y:ℤ)-n) (fun v => (v+n).toNat) ?_ ?_ ?_ ?_ ?_
  · intro y hy; rw [mem_Ico] at hy; rw [mem_Ioo]; beta_reduce; constructor <;> omega
  · intro v hv; rw [mem_Ioo] at hv; rw [mem_Ico]; beta_reduce; constructor <;> omega
  · intro y hy; beta_reduce; omega
  · intro v hv; rw [mem_Ioo] at hv; beta_reduce; omega
  · intro y hy
    rw [mem_Ico] at hy
    beta_reduce
    unfold lg
    push_cast
    congr 1
    · rw [← om_eq L _ hL]
      unfold occ site
      rw [Nat.cast_sub hy.1]
      push_cast
      congr 5 <;> ring
    · congr 1; ring

theorem mean_step {n L l : ℕ} (hL : 0 < L) (hl : 1 ≤ l) (hln : l < 2*n) :
    |mpot n L l - mpot n L (l-1) - G L n ((l:ℤ)-n)| ≤ 2*(exp (-(((n:ℝ)-1/2)/L))*log (2*n)) := by
  have N0 : 0 < 2*n := by omega
  have l0 : (0:ℝ) < l := by exact_mod_cast hl
  have hf : log (l ! : ℝ) - log ((l-1)! : ℝ) = log l := by
    have : ((l:ℝ))*((l-1)! : ℝ) = l ! := by exact_mod_cast Nat.mul_factorial_pred (by omega)
    rw [← this,log_mul l0.ne' (by exact_mod_cast (Nat.factorial_pos _).ne')]; ring
  have sh (y : ℕ) : lg (l-1) y = lg l (y+1) := by
    unfold lg; rw [Nat.cast_sub hl]; push_cast; congr 1; ring
  have ab := abel (occ n L) (lg l) (2*n) N0
  rw [← G_range L n l hL] at ab
  have e : mpot n L l - mpot n L (l-1) = log l -
      ∑ y ∈ range (2*n), occ n L y*(lg l y - lg l (y+1)) := by
    unfold mpot
    simp_rw [mul_sub,sh]
    rw [sum_sub_distrib,← hf]; ring
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set δ := occ n L (2*n-1)
  have s1 : site n (2*n-1) = (n:ℝ)-1/2 := by
    unfold site; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have s0 : site n 0 = -((n:ℝ)-1/2) := by unfold site; push_cast; ring
  have o0 : occ n L 0 = 1-δ := by
    unfold δ occ
    rw [s0,s1,neg_div,exp_neg]
    have := exp_pos (((n:ℝ)-1/2)/L)
    field_simp
    ring
  have δ0 : 0 < δ := occ_pos _ _ _
  have δ1 : δ ≤ exp (-(((n:ℝ)-1/2)/L)) := by
    unfold δ occ
    rw [s1,exp_neg,← one_div]
    have := exp_pos (((n:ℝ)-1/2)/L)
    exact one_div_le_one_div_of_le this (by linarith)
  have lg0 : lg l 0 = log l := by unfold lg; simp
  have lgn : lg l (2*n) = log ((2*n-l:ℕ):ℝ) := by
    unfold lg; rw [Nat.cast_sub hln.le,← log_neg_eq_log]; congr 1; ring
  have big (z : ℕ) (h1 : 1 ≤ z) (h2 : z ≤ 2*n) : 0 ≤ log (z:ℝ) ∧ log (z:ℝ) ≤ log (2*n) := by
    have a : (1:ℝ) ≤ z := by exact_mod_cast h1
    have b : (z:ℝ) ≤ 2*n := by exact_mod_cast h2
    exact ⟨log_nonneg a,log_le_log (by linarith) b⟩
  obtain ⟨a1,a2⟩ := big l hl hln.le
  obtain ⟨b1,b2⟩ := big (2*n-l) (by omega) (by omega)
  have fin : mpot n L l - mpot n L (l-1) - G L n ((l:ℤ)-n) =
      δ*(log l + log ((2*n-l:ℕ):ℝ)) := by
    rw [e,ab,o0,lg0,lgn]; ring
  rw [fin,abs_of_nonneg (by positivity)]
  calc _ ≤ exp (-(((n:ℝ)-1/2)/L))*(log (2*n)+log (2*n)) :=
        mul_le_mul δ1 (by linarith) (by positivity) (exp_pos _).le
    _ = _ := by ring

theorem mean_sum {n L k x : ℕ} (hL : 0 < L) (hk : k ≤ x) (hx : x < 2*n) :
    |mpot n L x - mpot n L (x-k) - H L n k ((x:ℤ)-n)| ≤
      k*(2*(exp (-(((n:ℝ)-1/2)/L))*log (2*n))) := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    have a := ih (by omega)
    have b := mean_step (n:=n) (l:=x-k) hL (by omega) (by omega)
    have e : H L n (k+1) ((x:ℤ)-n) = H L n k ((x:ℤ)-n) + G L n (((x-k:ℕ):ℤ)-n) := by
      unfold H; rw [sum_range_succ]; congr 2; omega
    rw [show x-(k+1) = x-k-1 by omega,e]
    push_cast
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem tiny : ∀ᶠ n : ℕ in atTop,
    2*(n:ℝ)*(2*(exp (-(((n:ℝ)-1/2)/lengthScale n))*log (2*n))) ≤ 1 := by
  have lim : Tendsto (fun n : ℕ => 8*exp 1*((n:ℝ)^(2:ℝ)*exp (-(1/4)*(n:ℝ)^(1/2:ℝ)))) atTop (𝓝 0) := by
    have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (1/4) (by norm_num)).comp
      ((tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have b := a.const_mul (8*exp 1)
    rw [mul_zero] at b
    refine b.congr fun n => ?_
    simp only [Function.comp]
    rw [← rpow_mul (Nat.cast_nonneg n)]
    norm_num
  filter_upwards [lim.eventually_le_const one_pos,eventually_gt_atTop 0] with n h hn
  have hL := length_positive hn
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : (1:ℝ) ≤ lengthScale n := by exact_mod_cast hL
  have l4 : (lengthScale n:ℝ) ≤ 4*√n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by linarith)]
    have : (lengthScale n:ℝ)^2 ≤ 16*n := by exact_mod_cast length_sq n
    linarith
  have r : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have a : exp (-(((n:ℝ)-1/2)/lengthScale n)) ≤ exp 1*exp (-(1/4)*(n:ℝ)^(1/2:ℝ)) := by
    rw [← exp_add,← sqrt_eq_rpow]
    apply exp_le_exp.mpr
    have x : (1/4)*√(n:ℝ) ≤ n/lengthScale n := by
      rw [le_div_iff₀ (by linarith)]
      calc _ ≤ (1/4)*√(n:ℝ)*(4*√n) := mul_le_mul_of_nonneg_left l4 (by positivity)
        _ = √(n:ℝ)*√n := by ring
        _ = n := Real.mul_self_sqrt (by linarith)
    have y : (1/2:ℝ)/lengthScale n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [sub_div]; linarith
  have b : log (2*(n:ℝ)) ≤ 2*n := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2*n by linarith); linarith
  have c : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by linarith)
  refine le_trans ?_ h
  rw [rpow_two]
  calc _ ≤ 2*(n:ℝ)*(2*((exp 1*exp (-(1/4)*(n:ℝ)^(1/2:ℝ)))*(2*n))) := by gcongr
    _ = _ := by ring

/-- The weights of the hooks of a usual bead set. -/
theorem hook_mean : ∀ᶠ n : ℕ in atTop, ∀ B ∈ beads n n, ¬ wild n B → ∀ k x : ℕ, 0 < k →
    x ∈ B → k ≤ x → x-k ∉ B →
      |log |hook B k x| + log k - H (lengthScale n) n k ((x:ℤ)-n)| ≤ 2*(n:ℝ)^(3/8:ℝ) + 1 := by
  filter_upwards [tiny,eventually_gt_atTop 0] with n ht hn B hB hw k x hk hx hkx h
  have hL := length_positive hn
  have xr := mem_range.mp (beads_sub hB hx)
  unfold wild at hw
  push_neg at hw
  have a := hw x xr
  have b := hw (x-k) (by omega)
  have m := mean_sum hL hkx xr
  have m' : (k:ℝ)*(2*(exp (-(((n:ℝ)-1/2)/lengthScale n))*log (2*n))) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) ht
    · exact_mod_cast (show k ≤ 2*n by omega)
    · have : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by
        have : (1:ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      positivity
  rw [(hook_size hk hx hkx h).2,pot_dev n (lengthScale n),pot_dev n (lengthScale n)]
  have m := m.trans m'
  rw [abs_le] at a b m ⊢
  constructor <;> linarith [a.1,a.2,b.1,b.2,m.1,m.2]

end SignLaws.Long
