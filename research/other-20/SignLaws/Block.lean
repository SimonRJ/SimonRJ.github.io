import SignLaws.Line
import CycleWeights
import Hopkins.ExponentialMGF
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Comparison of a random partition with independent multiplicities

Let `B` be a finite set of part sizes that does not contain `1`. The joint law
of the multiplicities `f(m)`, `m ∈ B`, of a uniformly distributed partition is
at most `C exp(16 √|B|)` times the law of independent geometric variables.
The proof is a bijective argument: parts with sizes in `B` are exchanged
against other parts from `B` and parts equal to `1`.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace SignLaws.Block
open OPAC038 OPAC038.Limit OPAC038.Singletons OPAC038.CycleWeights

theorem profile_of_sum {N K : ℕ} {f : ℕ → ℕ} (h0 : f 0 = 0) (hK : ∀ i, K < i → f i = 0)
    (hs : ∑ i ∈ Icc 1 K, i * f i = N) : OPAC038.Profile N f := by
  have small (i : ℕ) (hi : N < i) : f i = 0 := by
    by_contra h
    have i1 : i ≤ K := by by_contra q; exact h (hK i (by omega))
    have := single_le_sum (f:=fun i => i*f i) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨by omega,i1⟩ : i ∈ Icc 1 K)
    simp only [hs] at this
    have : i*1 ≤ i*f i := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨h0,small,?_⟩
  rw [CycleWeights.weight_eq,← hs]
  rcases le_total N K with h|h
  · refine sum_subset (Icc_subset_Icc_right (by omega)) fun i hi hn => ?_
    rw [mem_Icc] at hi hn
    rw [small i (by omega),mul_zero]
  · refine (sum_subset (Icc_subset_Icc_right (by omega)) fun i hi hn => ?_).symm
    rw [mem_Icc] at hi hn
    rw [hK i (by omega),mul_zero]

theorem sum_of_profile {N K : ℕ} (hNK : N ≤ K) {f : ℕ → ℕ} (h : OPAC038.Profile N f) :
    ∑ i ∈ Icc 1 K, i * f i = N := by
  obtain ⟨_,a,b⟩ := h
  rw [CycleWeights.weight_eq] at b
  rw [← b]
  refine (sum_subset (Icc_subset_Icc_right (by omega)) fun i hi hn => ?_).symm
  rw [mem_Icc] at hi hn
  rw [a i (by omega),mul_zero]

variable {B : Finset ℕ}

def size (i : ↥B → ℕ) : ℕ := ∑ m, m.1 * i m

/-- Choices of multiplicities in `B` with total size at most `J`. -/
def few (B : Finset ℕ) (J : ℕ) : Finset (↥B → ℕ) :=
  (Fintype.piFinset fun _ => range (J+1)).filter fun i => size i ≤ J

theorem mem_few (h0 : 0 ∉ B) {J : ℕ} {i : ↥B → ℕ} : i ∈ few B J ↔ size i ≤ J := by
  simp only [few,mem_filter,Fintype.mem_piFinset,mem_range,and_iff_right_iff_imp]
  intro h m
  have a : m.1 * i m ≤ size i :=
    single_le_sum (f:=fun m : ↥B => m.1 * i m) (fun _ _ => Nat.zero_le _) (mem_univ m)
  have m0 : 0 < m.1 := Nat.pos_of_ne_zero fun h => h0 (h ▸ m.2)
  have := Nat.le_mul_of_pos_left (i m) m0
  omega

/-- The new cycle type: multiplicities `j` in `B`, and the remaining size in parts `1`. -/
def change (J : ℕ) (f : ℕ → ℕ) (j : ↥B → ℕ) : ℕ → ℕ := fun m =>
  if h : m ∈ B then j ⟨m,h⟩ else if m = 1 then f 1 + (J - size j) else f m

theorem exchange (h0 : 0 ∉ B) (h1 : 1 ∉ B) {n J : ℕ} (i : ↥B → ℕ) (hi : size i ≤ n) :
    ((rows n).filter fun f => ∀ m : ↥B, f m = i m).card * (few B J).card ≤
      p (n - size i + J) := by
  rw [← card_product]
  have cr : (rows (n - size i + J)).card = p (n - size i + J) := by
    rw [rows,List.toFinset_card_of_nodup (columns_nd _)]; rfl
  rw [← cr]
  refine card_le_card_of_injOn (fun x => change J x.1 x.2) ?_ ?_
  · rintro ⟨f,j⟩ hx
    obtain ⟨hf,hj⟩ := mem_product.mp (mem_coe.mp hx)
    obtain ⟨hf,fi⟩ := mem_filter.mp hf
    have hf : OPAC038.Profile n f := CycleWeights.mem.mp hf
    have hj := (mem_few h0).mp hj
    simp only at fi hj
    refine mem_coe.mpr (CycleWeights.mem.mpr ?_)
    obtain ⟨K,Kn,KJ,KB⟩ : ∃ K, n ≤ K ∧ 1 ≤ K ∧ ∀ m ∈ B, m ≤ K :=
      ⟨n+1+B.sup id,by omega,by omega,fun m hm => by
        have := le_sup (f:=id) hm; simp only [id] at this; omega⟩
    have BI : B ⊆ Icc 1 K := fun m hm => mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero fun h => h0 (h ▸ hm),KB m hm⟩
    refine profile_of_sum (K:=K) ?_ ?_ ?_
    · simpa [change,h0] using hf.1
    · intro m hm
      have : m ∉ B := fun h => by have := KB m h; omega
      simp only [change,this,dif_neg,not_false_eq_true,show m ≠ 1 by omega,if_false]
      exact hf.2.1 m (by omega)
    · have total := sum_of_profile Kn hf
      rw [← sum_sdiff BI] at total ⊢
      have onB (g : ℕ → ℕ) (k : ↥B → ℕ) (hg : ∀ m : ↥B, g m = k m) :
          ∑ m ∈ B, m * g m = size k := by
        rw [size,← sum_coe_sort B]
        exact sum_congr rfl fun m _ => by rw [hg]
      rw [onB f i fi] at total
      rw [onB (change J f j) j (fun m => by simp [change])]
      have one : 1 ∈ Icc 1 K \ B := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨le_rfl,KJ⟩,h1⟩
      rw [← add_sum_erase _ _ one] at total ⊢
      have rest : ∑ m ∈ (Icc 1 K \ B).erase 1, m * change J f j m =
          ∑ m ∈ (Icc 1 K \ B).erase 1, m * f m := by
        refine sum_congr rfl fun m hm => ?_
        obtain ⟨a,b⟩ := mem_erase.mp hm
        simp [change,(mem_sdiff.mp b).2,a]
      rw [rest]
      have : change J f j 1 = f 1 + (J - size j) := by simp [change,h1]
      change 1 * change J f j 1 + _ + _ = _
      rw [this]
      omega
  · rintro ⟨f,j⟩ hx ⟨g,k⟩ hy e
    obtain ⟨hf,hj⟩ := mem_product.mp (mem_coe.mp hx)
    obtain ⟨hg,hk⟩ := mem_product.mp (mem_coe.mp hy)
    have fi := (mem_filter.mp hf).2
    have gi := (mem_filter.mp hg).2
    simp only at e fi gi
    have jk : j = k := by
      funext m
      have := congrFun e m.1
      simpa [change] using this
    subst jk
    refine Prod.ext ?_ rfl
    funext m
    simp only
    by_cases hm : m ∈ B
    · exact (fi ⟨m,hm⟩).trans (gi ⟨m,hm⟩).symm
    have := congrFun e m
    by_cases m1 : m = 1
    · subst m1; simp [change,h1] at this; omega
    · simpa [change,hm,m1] using this

/-! ### Products of geometric sums -/

theorem box_sum (R : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ Fintype.piFinset fun _ : ↥B => range R, ∏ m : ↥B, x m ^ i m =
      ∏ m ∈ B, ∑ j ∈ range R, x m ^ j := by
  rw [← prod_coe_sort B,prod_univ_sum]

theorem box_le {x : ℕ → ℝ} (h0 : ∀ m ∈ B, 0 ≤ x m) (h1 : ∀ m ∈ B, x m < 1)
    (T : Finset (↥B → ℕ)) : ∑ i ∈ T, ∏ m : ↥B, x m ^ i m ≤ ∏ m ∈ B, (1 - x m)⁻¹ := by
  obtain ⟨R,hR⟩ : ∃ R, T ⊆ Fintype.piFinset fun _ : ↥B => range R := by
    refine ⟨(T.sup fun i : ↥B → ℕ => univ.sup i)+1,fun i hi => Fintype.mem_piFinset.mpr fun m => ?_⟩
    have a := le_sup (f:=fun i : ↥B → ℕ => univ.sup i) hi
    have b := le_sup (f:=i) (mem_univ m)
    rw [mem_range]
    simp only at a
    omega
  refine (sum_le_sum_of_subset_of_nonneg hR fun i _ _ =>
    prod_nonneg fun (m : ↥B) _ => pow_nonneg (h0 m.1 m.2) _).trans ?_
  rw [box_sum]
  refine prod_le_prod (fun m hm => sum_nonneg fun j _ => pow_nonneg (h0 m hm) _) fun m hm => ?_
  rw [← tsum_geometric_of_lt_one (h0 m hm) (h1 m hm)]
  exact (summable_geometric_of_lt_one (h0 m hm) (h1 m hm)).sum_le_tsum _
    fun j _ => pow_nonneg (h0 m hm) _

/-- The mean of a geometric variable with ratio `exp(-t m)`. -/
def mean (t : ℝ) (m : ℕ) : ℝ := exp (-(t*m)) / (1 - exp (-(t*m)))

theorem mean_pos {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) : 0 < mean t m := by
  have : exp (-(t*m)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : (0:ℝ) < m := by exact_mod_cast hm
    have := mul_pos ht this; linarith)
  exact div_pos (exp_pos _) (by linarith)

theorem mean_le {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 0 < m) : mean t m * (t*m) ≤ 1 := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have y := mul_pos ht mp
  have lt : exp (-(t*m)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have : t*m*exp (-(t*m)) + exp (-(t*m)) ≤ 1 := by
    have a := add_one_le_exp (t*m)
    have b := mul_le_mul_of_nonneg_right a (exp_pos (-(t*m))).le
    rw [← exp_add,add_neg_cancel,exp_zero] at b
    linarith
  unfold mean
  rw [div_mul_eq_mul_div,div_le_one (by linarith)]
  linarith

theorem ratio_bound {x h : ℝ} (x0 : 0 < x) (x1 : x < 1) (hh : |h| ≤ 1)
    (he : x/(1-x)*|h| ≤ 1/4) :
    x*exp h < 1 ∧ (1-x)*(1-x*exp h)⁻¹ ≤ exp (x/(1-x)*h + (x/(1-x)+4*(x/(1-x))^2)*h^2) := by
  have d : 0 < 1-x := by linarith
  set e := x/(1-x) with hedef
  have e0 : 0 < e := div_pos x0 d
  have ex : e*(1-x) = x := by rw [hedef]; field_simp
  have b1 := Real.abs_exp_sub_one_sub_id_le hh
  have b2 := Real.abs_exp_sub_one_le hh
  set y := e*(exp h-1) with hy
  have ya : |y| ≤ 1/2 := by
    rw [hy,abs_mul,abs_of_pos e0]
    calc e*|exp h-1| ≤ e*(2*|h|) := mul_le_mul_of_nonneg_left b2 e0.le
      _ = 2*(e*|h|) := by ring
      _ ≤ 1/2 := by linarith
  have yh : y ≤ 1/2 := (le_abs_self y).trans ya
  have f : 1-x*exp h = (1-x)*(1-y) := by rw [hy]; linear_combination (exp h-1)*ex
  have p1 : 0 < 1-y := by linarith
  have q : 0 < 1-x*exp h := by rw [f]; exact mul_pos d p1
  refine ⟨by linarith,?_⟩
  rw [f,mul_inv,← mul_assoc,mul_inv_cancel₀ d.ne',one_mul]
  have l : (1-y)⁻¹ ≤ exp (y+y^2) := by
    have := Hopkins.exp_ratio_quadratic yh
    rw [div_le_iff₀ p1] at this
    rw [inv_le_iff_one_le_mul₀ p1]
    calc 1 = exp (-y)*exp y := by rw [← exp_add]; simp
      _ ≤ exp (y^2)*(1-y)*exp y := mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = _ := by rw [exp_add]; ring
  refine l.trans (exp_le_exp.mpr ?_)
  have u : y ≤ e*h+e*h^2 := by
    have := (abs_le.mp b1).2
    rw [hy]
    have := mul_le_mul_of_nonneg_left (show exp h-1 ≤ h+h^2 by linarith) e0.le
    linarith
  have w : y^2 ≤ 4*e^2*h^2 := by
    have : (exp h-1)^2 ≤ (2*|h|)^2 := by
      rw [← sq_abs (exp h-1)]; exact pow_le_pow_left₀ (abs_nonneg _) b2 2
    rw [mul_pow,sq_abs] at this
    calc y^2 = e^2*(exp h-1)^2 := by rw [hy]; ring
      _ ≤ e^2*(2^2*h^2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  linarith

theorem prod_ratio {t : ℝ} (ht : 0 < t) (h0 : 0 ∉ B) {H : ℕ → ℝ}
    (a : ∀ m ∈ B, |H m| ≤ 1) (b : ∀ m ∈ B, mean t m * |H m| ≤ 1/4) :
    (∀ m ∈ B, exp (-(t*m))*exp (H m) < 1) ∧
    ∏ m ∈ B, (1 - exp (-(t*m))*exp (H m))⁻¹ ≤
      (∏ m ∈ B, (1 - exp (-(t*m)))⁻¹) *
        exp (∑ m ∈ B, (mean t m*H m + (mean t m + 4*mean t m^2)*H m^2)) := by
  have lt (m : ℕ) (hm : m ∈ B) : exp (-(t*m)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < m := Nat.pos_of_ne_zero fun h => h0 (h ▸ hm)
    have : (0:ℝ) < m := by exact_mod_cast this
    have := mul_pos ht this; linarith)
  have r (m : ℕ) (hm : m ∈ B) := ratio_bound (exp_pos (-(t*m))) (lt m hm) (a m hm) (b m hm)
  refine ⟨fun m hm => (r m hm).1,?_⟩
  rw [exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun m hm => inv_nonneg.mpr (by linarith [(r m hm).1])) fun m hm => ?_
  have d : 0 < 1 - exp (-(t*m)) := by linarith [lt m hm]
  have := mul_le_mul_of_nonneg_left (r m hm).2 (inv_nonneg.mpr d.le)
  rwa [← mul_assoc,inv_mul_cancel₀ d.ne',one_mul] at this

theorem exp_size (t : ℝ) (i : ↥B → ℕ) :
    exp (-(t*size i)) = ∏ m : ↥B, exp (-(t*m)) ^ i m := by
  simp_rw [← exp_nat_mul]
  rw [← exp_sum]
  congr 1
  rw [size]; push_cast
  rw [mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun m _ => by ring

/-- There are many choices of multiplicities whose total size is near the mean. -/
theorem many {t : ℝ} (ht : 0 < t) (h0 : 0 ∉ B) (hB : ∀ m ∈ B, t*m ≤ 1) :
    ∃ J : ℕ, ∏ m ∈ B, (1 - exp (-(t*m)))⁻¹ ≤
      2 * exp (16*√(#B+1:ℝ) + t) * exp (-(t*J)) * #(few B J) := by
  set b : ℝ := √(#B+1:ℝ) with hb
  have b1 : 1 ≤ b := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg #B : (0:ℝ) ≤ #B)])
  have b2 : b^2 = #B+1 := Real.sq_sqrt (by positivity)
  set δ := t/(4*b) with hδ
  have δ0 : 0 < δ := by positivity
  set μ : ℝ := ∑ m ∈ B, mean t m * m with hμ
  have pos (m : ℕ) (hm : m ∈ B) : 0 < m := Nat.pos_of_ne_zero fun h => h0 (h ▸ hm)
  have q1 : 1/(4*b) ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have small (m : ℕ) (hm : m ∈ B) : δ*m ≤ 1/4 := by
    have : δ*m = 1/(4*b)*(t*m) := by rw [hδ]; ring
    rw [this]
    have := mul_le_mul q1 (hB m hm) (by positivity) (by norm_num)
    linarith
  have small' (m : ℕ) (hm : m ∈ B) : mean t m*(δ*m) ≤ 1/(4*b) := by
    have : mean t m*(δ*m) = 1/(4*b)*(mean t m*(t*m)) := by rw [hδ]; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (mean_le ht (pos m hm))
  have quad : ∑ m ∈ B, (mean t m + 4*mean t m^2)*(δ*m)^2 ≤ 5/16 := by
    have each (m : ℕ) (hm : m ∈ B) : (mean t m + 4*mean t m^2)*(δ*m)^2 ≤ 5/(16*b^2) := by
      have x := small' m hm
      have x0 : 0 ≤ mean t m*(δ*m) := mul_nonneg (mean_pos ht (pos m hm)).le (by positivity)
      have y : δ*m ≤ 1/(4*b) := by
        have : δ*m = 1/(4*b)*(t*m) := by rw [hδ]; ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) (hB m hm)
      calc _ = mean t m*(δ*m)*(δ*m) + 4*(mean t m*(δ*m))^2 := by ring
        _ ≤ 1/(4*b)*(1/(4*b)) + 4*(1/(4*b))^2 := by gcongr
        _ = _ := by field_simp; ring
    refine (sum_le_sum each).trans ?_
    rw [sum_const,nsmul_eq_mul,b2,mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg #B : (0:ℝ) ≤ #B)]
  have up := prod_ratio ht h0 (H:=fun m => δ*m)
    (fun m hm => by
      show |δ*m| ≤ 1
      rw [abs_of_nonneg (by positivity)]; linarith [small m hm])
    (fun m hm => by
      show mean t m*|δ*m| ≤ 1/4
      rw [abs_of_nonneg (by positivity)]; exact (small' m hm).trans q1)
  have dn := prod_ratio ht h0 (H:=fun m => -(δ*m))
    (fun m hm => by
      show |-(δ*m)| ≤ 1
      rw [abs_neg,abs_of_nonneg (by positivity)]; linarith [small m hm])
    (fun m hm => by
      show mean t m*|-(δ*m)| ≤ 1/4
      rw [abs_neg,abs_of_nonneg (by positivity)]; exact (small' m hm).trans q1)
  have sup : ∑ m ∈ B, (mean t m*(δ*m) + (mean t m + 4*mean t m^2)*(δ*m)^2) ≤ δ*μ+5/16 := by
    rw [sum_add_distrib]
    have : ∑ m ∈ B, mean t m*(δ*m) = δ*μ := by
      rw [hμ,mul_sum]; exact sum_congr rfl fun m _ => by ring
    linarith
  have sdn : ∑ m ∈ B, (mean t m*(-(δ*m)) + (mean t m + 4*mean t m^2)*(-(δ*m))^2) ≤ -(δ*μ)+5/16 := by
    simp_rw [neg_sq]
    rw [sum_add_distrib]
    have : ∑ m ∈ B, mean t m*(-(δ*m)) = -(δ*μ) := by
      rw [hμ,mul_sum,← sum_neg_distrib]; exact sum_congr rfl fun m _ => by ring
    linarith
  set z := ∏ m ∈ B, (1 - exp (-(t*m)))⁻¹ with hz
  have lt (m : ℕ) (hm : m ∈ B) : exp (-(t*m)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : (0:ℝ) < m := by exact_mod_cast pos m hm
    have := mul_pos ht this; linarith)
  have z0 : 0 < z := prod_pos fun m hm => inv_pos.mpr (by linarith [lt m hm])
  set Δ := 8*b/t with hΔ
  have dD : δ*Δ = 2 := by rw [hδ,hΔ]; field_simp; ring
  set J := ⌈μ+Δ⌉₊ with hJ
  have J1 : μ+Δ ≤ J := Nat.le_ceil _
  have μ0 : 0 ≤ μ := sum_nonneg fun m hm => mul_nonneg (mean_pos ht (pos m hm)).le (Nat.cast_nonneg _)
  have J2 : (J:ℝ) ≤ μ+Δ+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have e4 : exp (-2+5/16:ℝ) ≤ 1/4 := by
    have : exp (-2+5/16:ℝ) = (exp (27/16))⁻¹ := by rw [← exp_neg]; norm_num
    rw [this,inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 27/16 by norm_num)
    norm_num at this ⊢
    linarith
  refine ⟨J,?_⟩
  -- all sums over boxes
  have fin (R : ℕ) : ∏ m ∈ B, ∑ j ∈ range R, exp (-(t*m)) ^ j ≤
      z*(1/4) + z*(1/4) + exp (-(t*(μ-Δ)))*#(few B J) := by
    rw [← box_sum]
    simp_rw [← exp_size]
    have split (i : ↥B → ℕ) : exp (-(t*size i)) ≤
        exp (-(δ*J))*∏ m : ↥B, (exp (-(t*m))*exp (δ*m)) ^ i m +
        exp (δ*(μ-Δ))*∏ m : ↥B, (exp (-(t*m))*exp (-(δ*m))) ^ i m +
        (if i ∈ few B J then exp (-(t*(μ-Δ))) else 0) := by
      have p1 : ∏ m : ↥B, (exp (-(t*m))*exp (δ*m)) ^ i m = exp (-(t*size i))*exp (δ*size i) := by
        have := exp_size (B:=B) (-δ) i
        simp only [neg_mul,neg_neg] at this
        simp_rw [mul_pow]
        rw [prod_mul_distrib,← exp_size,this]
      have p2 : ∏ m : ↥B, (exp (-(t*m))*exp (-(δ*m))) ^ i m =
          exp (-(t*size i))*exp (-(δ*size i)) := by
        simp_rw [mul_pow]
        rw [prod_mul_distrib,← exp_size,← exp_size]
      rw [p1,p2]
      have E := exp_pos (-(t*size i))
      have n1 : 0 ≤ exp (-(δ*J))*(exp (-(t*size i))*exp (δ*size i)) := by positivity
      have n2 : 0 ≤ exp (δ*(μ-Δ))*(exp (-(t*size i))*exp (-(δ*size i))) := by positivity
      by_cases c : i ∈ few B J
      · rw [if_pos c]
        rcases le_total (μ-Δ) (size i) with d|d
        · have : exp (-(t*size i)) ≤ exp (-(t*(μ-Δ))) := exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left d ht.le; linarith)
          linarith
        · have : exp (-(t*size i)) ≤ exp (δ*(μ-Δ))*(exp (-(t*size i))*exp (-(δ*size i))) := by
            rw [← exp_add,← exp_add]
            exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left d δ0.le; linarith)
          have := exp_pos (-(t*(μ-Δ)))
          linarith
      · rw [if_neg c]
        have d : (J:ℝ) ≤ size i := by
          rw [mem_few h0] at c
          exact_mod_cast (by omega : J ≤ size i)
        have : exp (-(t*size i)) ≤ exp (-(δ*J))*(exp (-(t*size i))*exp (δ*size i)) := by
          rw [← exp_add,← exp_add]
          exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left d δ0.le; linarith)
        linarith
    refine (sum_le_sum fun i _ => split i).trans ?_
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · have a := box_le (B:=B) (x:=fun m => exp (-(t*m))*exp (δ*m)) (fun m _ => by positivity)
        up.1 (Fintype.piFinset fun _ : ↥B => range R)
      calc _ ≤ exp (-(δ*J))*(z*exp (δ*μ+5/16)) := by
            refine mul_le_mul_of_nonneg_left (a.trans (up.2.trans ?_)) (exp_pos _).le
            exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr sup) z0.le
        _ = z*exp (-(δ*J)+(δ*μ+5/16)) := by rw [Real.exp_add (-(δ*J))]; ring
        _ ≤ z*(1/4) := by
            refine mul_le_mul_of_nonneg_left (le_trans (exp_le_exp.mpr ?_) e4) z0.le
            have := mul_le_mul_of_nonneg_left J1 δ0.le
            linarith
    · have a := box_le (B:=B) (x:=fun m => exp (-(t*m))*exp (-(δ*m))) (fun m _ => by positivity)
        dn.1 (Fintype.piFinset fun _ : ↥B => range R)
      calc _ ≤ exp (δ*(μ-Δ))*(z*exp (-(δ*μ)+5/16)) := by
            refine mul_le_mul_of_nonneg_left (a.trans (dn.2.trans ?_)) (exp_pos _).le
            exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr sdn) z0.le
        _ = z*exp (δ*(μ-Δ)+(-(δ*μ)+5/16)) := by rw [Real.exp_add (δ*(μ-Δ))]; ring
        _ ≤ z*(1/4) := by
            refine mul_le_mul_of_nonneg_left (le_trans (exp_le_exp.mpr ?_) e4) z0.le
            linarith
    · rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      exact_mod_cast card_le_card fun i hi => (mem_filter.mp hi).2
  have lim : Filter.Tendsto (fun R => ∏ m ∈ B, ∑ j ∈ range R, exp (-(t*m)) ^ j) Filter.atTop
      (nhds z) := tendsto_finset_prod _ fun m hm =>
    (hasSum_geometric_of_lt_one (exp_pos _).le (lt m hm)).tendsto_sum_nat
  have key := le_of_tendsto' lim fin
  have : z ≤ 2*(exp (-(t*(μ-Δ)))*#(few B J)) := by linarith
  refine this.trans ?_
  have : exp (-(t*(μ-Δ))) ≤ exp (16*b+t)*exp (-(t*J)) := by
    rw [← exp_add]
    have tD : t*Δ = 8*b := by rw [hΔ]; field_simp
    exact exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left J2 ht.le; linarith)
  have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg #(few B J) : (0:ℝ) ≤ _)
  linarith

/-- The exponential moment of a weighted sum of multiplicities in `B`. -/
theorem moment : ∃ (C : ℝ) (n₁ : ℕ), 0 < C ∧ 1 ≤ n₁ ∧ ∀ n ≥ n₁, ∀ (B : Finset ℕ) (H : ℕ → ℝ),
    0 ∉ B → 1 ∉ B → (∀ m ∈ B, alpha/√(n:ℝ)*m ≤ 1) → (∀ m ∈ B, |H m| ≤ 1) →
    (∀ m ∈ B, mean (alpha/√(n:ℝ)) m * |H m| ≤ 1/4) →
    ∑ f ∈ rows n, exp (∑ m ∈ B, f m * H m) ≤ C * exp (16*√(#B+1:ℝ)) *
      exp (∑ m ∈ B, (mean (alpha/√(n:ℝ)) m*H m +
        (mean (alpha/√(n:ℝ)) m + 4*mean (alpha/√(n:ℝ)) m^2)*H m^2)) * p n := by
  obtain ⟨C,n₁,C0,h1,L⟩ := Line.line
  refine ⟨2*C*exp alpha,n₁,by positivity,h1,fun n hn B H h0 h1' hB a b => ?_⟩
  have np : (1:ℝ) ≤ n := by exact_mod_cast h1.trans hn
  have r1 : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr np
  have al := alpha_pos
  set t := alpha/√(n:ℝ) with ht
  have t0 : 0 < t := by positivity
  have t1 : t ≤ alpha := div_le_self al.le r1
  obtain ⟨J,hJ⟩ := many t0 h0 hB
  obtain ⟨lt,pr⟩ := prod_ratio t0 h0 a b
  have pn := positive_p n
  set z := ∏ m ∈ B, (1 - exp (-(t*m)))⁻¹ with hz
  have lt' (m : ℕ) (hm : m ∈ B) : exp (-(t*m)) < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < m := Nat.pos_of_ne_zero fun h => h0 (h ▸ hm)
    have : (0:ℝ) < m := by exact_mod_cast this
    have := mul_pos t0 this; linarith)
  have z0 : 0 < z := prod_pos fun m hm => inv_pos.mpr (by linarith [lt' m hm])
  let res (f : ℕ → ℕ) : ↥B → ℕ := fun m => f m
  set K := 2*exp (16*√(#B+1:ℝ)+t)*C*p n with hK
  have K0 : 0 < K := by positivity
  -- the number of cycle types with given multiplicities in `B`
  have fib (i : ↥B → ℕ) : (#{f ∈ rows n | res f = i}:ℝ) ≤ z⁻¹*K*exp (-(t*size i)) := by
    have eq : (rows n).filter (fun f => res f = i) =
        (rows n).filter fun f => ∀ m : ↥B, f m = i m := by
      refine filter_congr fun f _ => ⟨fun h m => congrFun h m,fun h => funext h⟩
    rw [eq]
    by_cases hi : size i ≤ n
    · have e : ((#{f ∈ rows n | ∀ m : ↥B, f m = i m}:ℝ))*#(few B J) ≤ p (n-size i+J) := by
        exact_mod_cast exchange h0 h1' i hi
      have q := L n hn (n-size i+J)
      have ex : alpha*(((n-size i+J:ℕ):ℝ)-n)/√(n:ℝ) = t*J - t*size i := by
        rw [ht]; push_cast [Nat.cast_sub hi]; ring
      rw [ex,exp_sub] at q
      set F : ℝ := ((#{f ∈ rows n | ∀ m : ↥B, f m = i m} : ℕ) : ℝ) with hF
      have F0 : 0 ≤ F := Nat.cast_nonneg _
      have g : z*F ≤ K*exp (-(t*size i)) := by
        calc z*F ≤ 2*exp (16*√(#B+1:ℝ)+t)*exp (-(t*J))*#(few B J)*F :=
              mul_le_mul_of_nonneg_right hJ F0
          _ = 2*exp (16*√(#B+1:ℝ)+t)*exp (-(t*J))*(F*#(few B J)) := by ring
          _ ≤ 2*exp (16*√(#B+1:ℝ)+t)*exp (-(t*J))*
                (C*(exp (t*J)/exp (t*size i))*p n) :=
              mul_le_mul_of_nonneg_left (e.trans q) (by positivity)
          _ = K*(exp (-(t*J))*exp (t*J))*exp (-(t*size i)) := by
              rw [hK,exp_neg (t*size i)]; ring
          _ = _ := by rw [← exp_add,neg_add_cancel,exp_zero,mul_one]
      calc F = z⁻¹*(z*F) := by field_simp
        _ ≤ z⁻¹*(K*exp (-(t*size i))) := mul_le_mul_of_nonneg_left g (inv_pos.mpr z0).le
        _ = _ := by ring
    · have : (rows n).filter (fun f => ∀ m : ↥B, f m = i m) = ∅ := by
        refine filter_eq_empty_iff.mpr fun f hf h => hi ?_
        have w := sum_of_profile le_rfl (CycleWeights.mem.mp hf)
        obtain ⟨_,o,_⟩ := CycleWeights.mem.mp hf
        have : size i = ∑ m ∈ B, m*f m := by
          rw [size,← sum_coe_sort B]
          exact sum_congr rfl fun m _ => by rw [h]
        rw [this,← w]
        refine sum_le_sum_of_ne_zero fun m hm hne => mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero fun h => h0 (h ▸ hm),?_⟩
        rcases le_or_lt m n with c|c
        · exact c
        · exact absurd (by rw [o m c,mul_zero]) hne
      rw [this,card_empty,Nat.cast_zero]
      positivity
  have G (f : ℕ → ℕ) : exp (∑ m ∈ B, f m*H m) = ∏ m : ↥B, exp (H m) ^ res f m := by
    simp_rw [← exp_nat_mul]
    rw [← exp_sum,← sum_coe_sort B]
  simp_rw [G]
  rw [← sum_fiberwise_of_maps_to (t:=(rows n).image res) (g:=res)
    fun f hf => mem_image_of_mem _ hf]
  have inner (i : ↥B → ℕ) : ∑ f ∈ rows n with res f = i, ∏ m : ↥B, exp (H m) ^ res f m ≤
      z⁻¹*K*∏ m : ↥B, (exp (-(t*m))*exp (H m)) ^ i m := by
    have : ∑ f ∈ rows n with res f = i, ∏ m : ↥B, exp (H m) ^ res f m =
        #{f ∈ rows n | res f = i} * ∏ m : ↥B, exp (H m) ^ i m := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
    rw [this]
    simp_rw [mul_pow]
    rw [prod_mul_distrib,← exp_size,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (fib i) (prod_nonneg fun m _ => by positivity)
  refine (sum_le_sum fun i _ => inner i).trans ?_
  rw [← mul_sum]
  have bx := box_le (B:=B) (x:=fun m => exp (-(t*m))*exp (H m)) (fun m _ => by positivity) lt
    ((rows n).image res)
  refine (mul_le_mul_of_nonneg_left (bx.trans pr) (by positivity)).trans ?_
  have E := exp_pos (∑ m ∈ B, (mean t m*H m + (mean t m + 4*mean t m^2)*H m^2))
  have e : z⁻¹*K*(z*exp (∑ m ∈ B, (mean t m*H m + (mean t m + 4*mean t m^2)*H m^2))) =
      K*exp (∑ m ∈ B, (mean t m*H m + (mean t m + 4*mean t m^2)*H m^2)) := by
    field_simp; ring
  rw [e]
  have : K ≤ 2*C*exp alpha*exp (16*√(#B+1:ℝ))*p n := by
    rw [hK,exp_add]
    have := mul_le_mul_of_nonneg_left (exp_le_exp.mpr t1)
      (show 0 ≤ 2*exp (16*√(#B+1:ℝ))*C*p n by positivity)
    linarith
  calc _ ≤ 2*C*exp alpha*exp (16*√(#B+1:ℝ))*p n*_ := mul_le_mul_of_nonneg_right this E.le
    _ = _ := by ring

end SignLaws.Block
