import SignLaws.FixRiemann
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds

/-!
# The characteristic function of the independent beads

The characteristic function of a linear statistic of independent beads is close to a
Gaussian one, and it has a uniform bound in the presence of the two dual variables of the
number of beads and of their sum.
-/
noncomputable section
open Finset Filter Topology
open scoped Real
namespace SignLaws.Fix
open SignLaws.Long Complex

theorem sqrt_top : Tendsto Real.sqrt atTop atTop := by
  have := tendsto_rpow_atTop (y:=1/2) (by norm_num)
  exact this.congr fun x => (Real.sqrt_eq_rpow x).symm

/-! ### One bead -/

theorem expI_taylor (a : ℝ) : ‖cexp (a*I) - (1+a*I-(a:ℂ)^2/2)‖ ≤ 4*|a|^3 := by
  rcases le_total |a| 1 with h|h
  · have := norm_exp_sub_sum_le_norm_mul_exp (a*I) 3
    simp only [sum_range_succ,range_zero,sum_empty,pow_zero,pow_one,Nat.factorial,norm_mul,norm_real,
      norm_I,mul_one,Real.norm_eq_abs] at this
    have e : (0:ℂ)+1/((1:ℕ):ℂ)+a*I/(((0+1)*1:ℕ):ℂ)+(a*I)^2/(((1+1)*((0+1)*1):ℕ):ℂ) = 1+a*I-(a:ℂ)^2/2 := by
      rw [mul_pow,I_sq]; push_cast; ring
    rw [e] at this
    refine this.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Real.exp_one_lt_d9
    exact (Real.exp_le_exp.mpr h).trans (by linarith)
  · have : ‖cexp (a*I) - (1+a*I-(a:ℂ)^2/2)‖ ≤ 1+(1+|a|+|a|^2/2) := by
      refine (norm_sub_le _ _).trans (add_le_add (norm_exp_ofReal_mul_I a).le ?_)
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · simp
      · simp
    refine this.trans ?_
    have h2 : |a| ≤ |a|^3 := by nlinarith [mul_le_mul h h (by norm_num) (abs_nonneg a)]
    have h3 : |a|^2 ≤ |a|^3 := pow_le_pow_right₀ h (by norm_num)
    linarith

/-- One factor of the centred characteristic function. -/
def fc (q x : ℝ) : ℂ := q*cexp ((x*(1-q):ℝ)*I) + (1-q)*cexp ((-(x*q):ℝ)*I)

theorem exp_second {s : ℝ} (hs : 0 ≤ s) : |Real.exp (-s) - (1-s)| ≤ s^2 := by
  rcases le_total s 1 with h|h
  · have := Real.abs_exp_sub_one_sub_id_le (x:=-s) (by rwa [abs_neg,abs_of_nonneg hs])
    rw [neg_sq] at this
    refine le_of_eq_of_le ?_ this
    congr 1; ring
  · have a := Real.exp_pos (-s)
    have b : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]; nlinarith

theorem fc_gauss {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : ℝ) :
    ‖fc q x - cexp ((-(q*(1-q)*x^2/2):ℝ))‖ ≤ q*(1-q)*(4*|x| ^3+x^4) := by
  have p : 0 ≤ 1-q := by linarith
  have w0 : 0 ≤ q*(1-q) := mul_nonneg h0 p
  have w1 : q*(1-q) ≤ 1 := by nlinarith
  have e1 := expI_taylor (x*(1-q))
  have e2 := expI_taylor (-(x*q))
  have e3 := exp_second (s:=q*(1-q)*x^2/2) (by positivity)
  have id : fc q x - cexp ((-(q*(1-q)*x^2/2):ℝ)) =
      q*(cexp ((x*(1-q):ℝ)*I) - (1+(x*(1-q):ℝ)*I-((x*(1-q):ℝ):ℂ)^2/2)) +
      (1-q:ℝ)*(cexp ((-(x*q):ℝ)*I) - (1+(-(x*q):ℝ)*I-((-(x*q):ℝ):ℂ)^2/2)) -
      ((Real.exp (-(q*(1-q)*x^2/2)) - (1-q*(1-q)*x^2/2) : ℝ):ℂ) := by
    unfold fc; push_cast; ring
  rw [id]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_real,Real.norm_eq_abs]
  have a : ‖(q:ℂ)*(cexp ((x*(1-q):ℝ)*I) - (1+(x*(1-q):ℝ)*I-((x*(1-q):ℝ):ℂ)^2/2)) +
      (1-q:ℝ)*(cexp ((-(x*q):ℝ)*I) - (1+(-(x*q):ℝ)*I-((-(x*q):ℝ):ℂ)^2/2))‖ ≤
      q*(4*|x*(1-q)|^3)+(1-q)*(4*|-(x*q)|^3) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left e1 h0
    · rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg p]
      exact mul_le_mul_of_nonneg_left e2 p
  refine (add_le_add a e3).trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg h0]
  have x3 : 0 ≤ |x|^3 := by positivity
  have b : q*(4*(|x| * (1-q))^3)+(1-q)*(4*(|x| * q)^3) ≤ q*(1-q)*(4*|x| ^3) := by
    have : q*(4*(|x| * (1-q))^3)+(1-q)*(4*(|x| * q)^3) = q*(1-q)*(4*|x| ^3)*((1-q)^2+q^2) := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  have c : (q*(1-q)*x^2/2)^2 ≤ q*(1-q)*x^4 := by
    have : (q*(1-q)*x^2/2)^2 = q*(1-q)*x^4*(q*(1-q)/4) := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  rw [mul_add]; linarith

theorem fc_norm {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : ℝ) :
    ‖fc q x‖ ≤ Real.exp (-(q*(1-q)*(1-Real.cos x))) := by
  have e : fc q x = cexp ((-(x*q):ℝ)*I)*((1-q+q*Real.cos x:ℝ)+(q*Real.sin x:ℝ)*I) := by
    unfold fc
    have : cexp ((x*(1-q):ℝ)*I) = cexp ((-(x*q):ℝ)*I)*(Real.cos x+Real.sin x*I) := by
      rw [ofReal_cos,ofReal_sin,← exp_mul_I,← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; push_cast; ring
  rw [e,norm_mul,norm_exp_ofReal_mul_I,one_mul]
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [← normSq_eq_norm_sq,normSq_add_mul_I,← Real.exp_nat_mul]
  have := Real.add_one_le_exp (((2:ℕ):ℝ)*(-(q*(1-q)*(1-Real.cos x))))
  refine le_trans (le_of_eq ?_) this
  push_cast
  linear_combination q^2*Real.sin_sq_add_cos_sq x

theorem prod_diff {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ih := ih (fun j hj => ha j (mem_insert_of_mem hj)) fun j hj => hb j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have : a i*∏ j ∈ s, a j - b i*∏ j ∈ s, b j =
        (a i-b i)*∏ j ∈ s, a j + b i*(∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_prod]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (prod_le_one (fun _ _ => norm_nonneg _) fun j hj => ha j (mem_insert_of_mem hj))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb i (mem_insert_self _ _))).trans ih

/-! ### All beads -/

/-- The centred characteristic function. -/
def pr (n L : ℕ) (f : ℕ → ℝ) : ℂ := ∏ i ∈ range (2*n), fc (occ n L i) (f i)

theorem pr_sum (n L : ℕ) (f : ℕ → ℝ) :
    ∑ B ∈ (range (2*n)).powerset, (ind n L B:ℂ)*cexp ((dev n L f B:ℝ)*I) = pr n L f := by
  classical
  unfold pr fc
  rw [prod_add]
  refine sum_congr rfl fun B hB => ?_
  have hB := mem_powerset.mp hB
  rw [prod_mul_distrib,prod_mul_distrib,← Complex.exp_sum,← Complex.exp_sum]
  have e : cexp ((dev n L f B:ℝ)*I) = cexp (∑ i ∈ B, ((f i*(1-occ n L i):ℝ):ℂ)*I)*
      cexp (∑ i ∈ range (2*n) \ B, ((-(f i*occ n L i):ℝ):ℂ)*I) := by
    rw [← Complex.exp_add,← sum_mul,← sum_mul,← add_mul,← ofReal_sum,← ofReal_sum,← ofReal_add]
    congr 3
    unfold dev
    rw [← sum_sdiff hB]
    simp only [mul_sub,mul_one,sum_sub_distrib,sum_neg_distrib]
    simp only [mul_comm]; ring
  rw [e]
  unfold ind
  push_cast; ring

theorem occ_nn (n L i : ℕ) : 0 ≤ occ n L i := (occ_pos n L i).le
theorem occ_l1 (n L i : ℕ) : occ n L i ≤ 1 := (occ_lt n L i).le

theorem pr_gauss (n L : ℕ) (f : ℕ → ℝ) :
    ‖pr n L f - cexp ((-(∑ i ∈ range (2*n), wt (site n i/L)*(f i)^2)/2:ℝ))‖ ≤
      ∑ i ∈ range (2*n), wt (site n i/L)*(4*|f i|^3+(f i)^4) := by
  have e : cexp ((-(∑ i ∈ range (2*n), wt (site n i/L)*(f i)^2)/2:ℝ)) =
      ∏ i ∈ range (2*n), cexp ((-(occ n L i*(1-occ n L i)*(f i)^2/2):ℝ)) := by
    rw [← Complex.exp_sum,← ofReal_sum]
    congr 2
    rw [← sum_neg_distrib,sum_div]
    exact sum_congr rfl fun i _ => by rw [occ_wt]; ring
  rw [e]
  unfold pr
  refine (prod_diff _ _ _ (fun i _ => ?_) fun i _ => ?_).trans (sum_le_sum fun i _ => ?_)
  · refine (fc_norm (occ_nn _ _ _) (occ_l1 _ _ _) _).trans (Real.exp_le_one_iff.mpr ?_)
    have := Real.cos_le_one (f i)
    rw [occ_wt]
    have := mul_nonneg (wt_pos (site n i/L)).le (by linarith : 0 ≤ 1-Real.cos (f i))
    linarith
  · rw [norm_exp,ofReal_re]
    refine Real.exp_le_one_iff.mpr ?_
    rw [occ_wt]
    have := mul_nonneg (wt_pos (site n i/L)).le (sq_nonneg (f i))
    linarith
  · have := fc_gauss (occ_nn n L i) (occ_l1 n L i) (f i)
    rwa [occ_wt] at this ⊢

/-- **Pointwise limit** of the characteristic functions. -/
theorem pr_limit (G : Polynomial ℝ) {L : ℕ → ℕ} (hL : Tendsto (fun n => (L n:ℝ)) atTop atTop)
    (hn : Tendsto (fun n : ℕ => (n:ℝ)/L n) atTop atTop) :
    Tendsto (fun n => pr n (L n) fun i => G.eval (site n i/L n)/√(L n)) atTop
      (𝓝 (cexp ((-(Ew (G^2))/2:ℝ)))) := by
  have m := sites_limit (G^2) hL hn
  have h4 := sites_limit (2*G^2+3*G^4) hL hn
  have s : Tendsto (fun n => √(L n:ℝ)) atTop atTop := sqrt_top.comp hL
  have main : Tendsto (fun n => cexp ((-(∑ i ∈ range (2*n), wt (site n i/L n)*
      (G.eval (site n i/L n)/√(L n))^2)/2:ℝ))) atTop (𝓝 (cexp ((-(Ew (G^2))/2:ℝ)))) := by
    refine ((Complex.continuous_exp.comp continuous_ofReal).tendsto _).comp ?_
    refine (m.neg.div_const 2).congr fun n => ?_
    rw [sum_div]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Polynomial.eval_pow]; ring
  have err : Tendsto (fun n => pr n (L n) (fun i => G.eval (site n i/L n)/√(L n)) -
      cexp ((-(∑ i ∈ range (2*n), wt (site n i/L n)*(G.eval (site n i/L n)/√(L n))^2)/2:ℝ))) atTop (𝓝 0) := by
    have t := h4.div_atTop s
    refine squeeze_zero_norm' ?_ t
    filter_upwards [hL.eventually_ge_atTop 1] with n h1
    refine (pr_gauss _ _ _).trans ?_
    rw [div_div,sum_div]
    refine sum_le_sum fun i _ => ?_
    have L0 : (0:ℝ) < L n := by linarith
    have r1 : 1 ≤ √(L n:ℝ) := Real.one_le_sqrt.mpr h1
    have r2 : √(L n:ℝ)^2 = L n := Real.sq_sqrt L0.le
    set r := √(L n:ℝ)
    set y := G.eval (site n i/L n)
    have r0 : 0 < r := by linarith
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat]
    change _ ≤ (2*y^2+3*y^4)*_/_
    rw [← r2,mul_comm (2*y^2+3*y^4),mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (wt_pos _).le
    rw [abs_div,abs_of_pos r0,div_pow,div_pow,le_div_iff₀ (by positivity)]
    have q1 : 2*|y|^3 ≤ y^2+y^4 := by
      have : 0 ≤ y^2*(1-|y|)^2 := by positivity
      have s2 : |y|^2 = y^2 := sq_abs y
      have : y^2*(1-|y|)^2 = y^2 - 2*(|y|^2 * |y|) + y^2*|y|^2 := by linear_combination (2 * |y|) * s2
      have s4 : y^2*|y|^2 = y^4 := by rw [s2]; ring
      have s5 : |y|^2 * |y| = |y|^3 := by ring
      rw [s4,s5] at this; linarith
    have q2 : y^4/r^4*(r^2*r) ≤ y^4 := by
      have : y^4/r^4*(r^2*r) = y^4/r := by field_simp; ring
      rw [this]; exact div_le_self (by positivity) r1
    have q3 : 4*(|y|^3/r^3)*(r^2*r) = 4*|y|^3 := by
      rw [show r^2*r = r^3 by ring,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    rw [add_mul,q3]; linarith
  have := err.add main
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-! ### The uniform bound -/

theorem cos_add_le (x y : ℝ) : 1-Real.cos (x+y) ≤ 2*(1-Real.cos x)+2*(1-Real.cos y) := by
  rw [Real.cos_add]
  nlinarith [Real.sin_sq_add_cos_sq x,Real.sin_sq_add_cos_sq y,Real.cos_le_one x,Real.cos_le_one y,
    sq_nonneg (Real.sin x-Real.sin y),sq_nonneg (Real.sin x+Real.sin y),
    mul_nonneg (by linarith [Real.cos_le_one x] : 0 ≤ 1-Real.cos x) (by linarith [Real.cos_le_one y] : 0 ≤ 1-Real.cos y)]

theorem cos_low (x : ℝ) : 1-Real.cos x ≤ x^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]

theorem cos_high {x : ℝ} (h : |x| ≤ π) : x^2/5 ≤ 1-Real.cos x := by
  have := Real.cos_le_one_sub_mul_cos_sq h
  have p := Real.pi_lt_d2
  have p0 := Real.pi_pos
  have : 1/5 ≤ 2/π^2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  nlinarith [sq_nonneg x]

/-- The dual variables have a definite effect on a window of beads. -/
theorem window {L : ℕ} (hL : 0 < L) {θ v : ℝ} (hθ : |θ| ≤ π) (hv : |v| ≤ π) :
    min (L:ℝ) (L*θ^2+(L:ℝ)^3*v^2) ≤ 125*∑ s ∈ range (2*L), (1-Real.cos (θ+v*((s:ℝ)-L+1/2))) := by
  set c : ℝ → ℝ := fun x => 1-Real.cos x
  have c0 (x : ℝ) : 0 ≤ c x := by have := Real.cos_le_one x; simp only [c]; linarith
  set f : ℕ → ℝ := fun s => θ+v*((s:ℝ)-L+1/2)
  set S := ∑ s ∈ range (2*L), c (f s)
  change _ ≤ 125*S
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0:ℝ) < L := by linarith
  have p0 := Real.pi_pos
  have p3 := Real.pi_gt_three
  have S0 : 0 ≤ S := sum_nonneg fun _ _ => c0 _
  -- differences
  have dif (j : ℕ) (hj : j ≤ L) : L*c (v*j) ≤ 4*S := by
    have a : ∀ s ∈ range L, c (v*j) ≤ 2*c (f (s+j))+2*c (f s) := fun s _ => by
      have := cos_add_le (f (s+j)) (-(f s))
      rw [Real.cos_neg] at this
      have e : f (s+j)+-(f s) = v*j := by simp only [f]; push_cast; ring
      rw [e] at this; exact this
    have b := sum_le_sum a
    rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at b
    have s1 : ∑ s ∈ range L, c (f s) ≤ S :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => c0 _
    have s2 : ∑ s ∈ range L, c (f (s+j)) ≤ S := by
      have : ∑ s ∈ range L, c (f (s+j)) = ∑ s ∈ (range L).map (addRightEmbedding j), c (f s) := by
        rw [sum_map]; rfl
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => c0 _
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      have := mem_range.mp hy
      exact mem_range.mpr (by simp only [addRightEmbedding_apply]; omega)
    linarith
  by_cases big : (L:ℝ) ≤ 4*S
  · exact (min_le_left _ _).trans (by linarith)
  have vS : (L:ℝ)^3*v^2 ≤ 20*S := by
    rcases le_total (|v| * L) π with h|h
    · have a := dif L le_rfl
      have b := cos_high (x:=v*L) (by rwa [abs_mul,abs_of_pos L0])
      have := mul_le_mul_of_nonneg_left b L0.le
      have e : (L:ℝ)*((v*L)^2/5) = L^3*v^2/5 := by ring
      rw [e] at this
      change _ ≤ (L:ℝ)*c (v*L) at this
      revert this a
      generalize (L:ℝ)*c (v*L) = A
      intro a this
      clear_value S
      linarith
    · exfalso
      apply big
      have v0 : 0 < |v| := by
        rcases (abs_nonneg v).eq_or_lt with e|e
        · rw [← e,zero_mul] at h; linarith
        · exact e
      set j := ⌊π/|v|⌋₊
      have q1 : 1 ≤ π/|v| := by rw [le_div_iff₀ v0]; linarith
      have j1 : (j:ℝ) ≤ π/|v| := Nat.floor_le (by linarith)
      have j2 : π/|v| < j+1 := Nat.lt_floor_add_one _
      have j3 : 1 ≤ j := Nat.le_floor (by exact_mod_cast q1)
      have j3' : (1:ℝ) ≤ j := by exact_mod_cast j3
      have jL : j ≤ L := by
        have : (j:ℝ) ≤ L := j1.trans (by rw [div_le_iff₀ v0]; linarith)
        exact_mod_cast this
      have a := dif j jL
      have up : |v| * j ≤ π := by rw [le_div_iff₀ v0] at j1; linarith
      have lo : π/2 ≤ |v| * j := by
        rw [div_lt_iff₀ v0] at j2; nlinarith
      have : 1 ≤ c (v*j) := by
        have : Real.cos (v*j) ≤ 0 := by
          rw [← Real.cos_abs,abs_mul,Nat.abs_cast]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le lo (by linarith)
        simp only [c]; linarith
      nlinarith
  have tS : (L:ℝ)*θ^2 ≤ 105*S := by
    have a : ∀ s ∈ range (2*L), c θ ≤ 2*c (f s)+v^2*L^2 := fun s hs => by
      have hs : s+1 ≤ 2*L := mem_range.mp hs
      have hs' : (s:ℝ)+1 ≤ 2*L := by exact_mod_cast hs
      have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
      have := cos_add_le (f s) (-(v*((s:ℝ)-L+1/2)))
      rw [Real.cos_neg] at this
      have e : f s+-(v*((s:ℝ)-L+1/2)) = θ := by simp only [f]; ring
      rw [e] at this
      have w := cos_low (v*((s:ℝ)-L+1/2))
      have z : ((s:ℝ)-L+1/2)^2 ≤ L^2 := by
        apply sq_le_sq'
        · linarith
        · linarith
      have : (v*((s:ℝ)-L+1/2))^2 ≤ v^2*L^2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left z (sq_nonneg _)
      simp only [c]; simp only [f]; simp only [f] at *; linarith
    have b := sum_le_sum a
    rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at b
    push_cast at b
    have h := cos_high hθ
    have := mul_le_mul_of_nonneg_left h L0.le
    have e : 2*(L:ℝ)*(v^2*L^2) = 2*(L^3*v^2) := by ring
    rw [e] at b
    change _ ≤ (L:ℝ)*c θ at this
    change 2*(L:ℝ)*c θ ≤ 2*S+2*(L^3*v^2) at b
    have t1 : (L:ℝ)*θ^2 = 5*(L*(θ^2/5)) := by ring
    rw [mul_assoc] at b
    rw [t1]
    revert this b
    generalize (L:ℝ)*(θ^2/5) = A
    generalize (L:ℝ)*c θ = B
    intro this b
    clear_value S
    linarith
  exact (min_le_right _ _).trans (by linarith)

theorem wt_low {x : ℝ} (h : |x| ≤ 1) : 1/12 ≤ wt x := by
  have key (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : 1/12 ≤ wt y := by
    unfold wt
    have a : 1 ≤ Real.exp y := Real.one_le_exp h0
    have b : Real.exp y ≤ 2.72 := (Real.exp_le_exp.mpr h1).trans (by linarith [Real.exp_one_lt_d9])
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  rcases le_total 0 x with a|a
  · exact key x a (by rwa [abs_of_nonneg a] at h)
  · rw [← wt_neg]; exact key _ (by linarith) (by rwa [abs_of_nonpos a] at h)

/-- **Uniform bound** for the characteristic function. -/
theorem pr_bound {n L : ℕ} (hL : 0 < L) (hn : L ≤ n) {θ v : ℝ} (hθ : |θ| ≤ π) (hv : |v| ≤ π)
    {h : ℕ → ℝ} {G : ℝ} (hG : ∀ i, |site n i| ≤ L → (h i)^2 ≤ G/L) :
    ‖pr n L fun i => θ+v*site n i+h i‖ ≤
      Real.exp G*Real.exp (-(1/3000*min (L:ℝ) (L*θ^2+(L:ℝ)^3*v^2))) := by
  have L0 : (0:ℝ) < L := by exact_mod_cast hL
  have w := window hL hθ hv
  set S := ∑ s ∈ range (2*L), (1-Real.cos (θ+v*((s:ℝ)-L+1/2)))
  set f : ℕ → ℝ := fun i => θ+v*site n i+h i
  have a : ‖pr n L f‖ ≤ Real.exp (-∑ i ∈ range (2*n), wt (site n i/L)*(1-Real.cos (f i))) := by
    unfold pr
    rw [norm_prod,← sum_neg_distrib,Real.exp_sum]
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    have := fc_norm (occ_nn n L i) (occ_l1 n L i) (f i)
    rwa [occ_wt] at this
  refine a.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have nn (i : ℕ) : 0 ≤ wt (site n i/L)*(1-Real.cos (f i)) :=
    mul_nonneg (wt_pos _).le (by linarith [Real.cos_le_one (f i)])
  have b : ∑ s ∈ range (2*L), wt (site n (n-L+s)/L)*(1-Real.cos (f (n-L+s))) ≤
      ∑ i ∈ range (2*n), wt (site n i/L)*(1-Real.cos (f i)) := by
    have : ∑ s ∈ range (2*L), wt (site n (n-L+s)/L)*(1-Real.cos (f (n-L+s))) =
        ∑ i ∈ (range (2*L)).map (addLeftEmbedding (n-L)), wt (site n i/L)*(1-Real.cos (f i)) := by
      rw [sum_map]; rfl
    rw [this]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun i _ _ => nn i
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    have := mem_range.mp hy
    exact mem_range.mpr (by simp only [addLeftEmbedding_apply]; omega)
  have c : ∀ s ∈ range (2*L), 1/24*(1-Real.cos (θ+v*((s:ℝ)-L+1/2))) - G/(24*L) ≤
      wt (site n (n-L+s)/L)*(1-Real.cos (f (n-L+s))) := fun s hs => by
    have hs : s+1 ≤ 2*L := mem_range.mp hs
    have hs' : (s:ℝ)+1 ≤ 2*L := by exact_mod_cast hs
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
    have e : site n (n-L+s) = (s:ℝ)-L+1/2 := by
      unfold site; push_cast [hn]; ring
    have ab : |site n (n-L+s)| ≤ L := by rw [e,abs_le]; constructor <;> linarith
    have w1 := wt_low (x:=site n (n-L+s)/L) (by rw [abs_div,abs_of_pos L0,div_le_one L0]; exact ab)
    have h1 := hG _ ab
    have h2 := cos_low (h (n-L+s))
    have h3 := cos_add_le (f (n-L+s)) (-(h (n-L+s)))
    rw [Real.cos_neg] at h3
    have e2 : f (n-L+s)+-(h (n-L+s)) = θ+v*((s:ℝ)-L+1/2) := by simp only [f]; rw [e]; ring
    rw [e2] at h3
    have p : 0 ≤ 1-Real.cos (f (n-L+s)) := by linarith [Real.cos_le_one (f (n-L+s))]
    have q := mul_le_mul_of_nonneg_right w1 p
    have : G/(24*L) = G/L/24 := by rw [div_div,mul_comm (24:ℝ)]
    rw [this]; linarith
  have d := (sum_le_sum c).trans b
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at d
  have e : ((2*L:ℕ):ℝ)*(G/(24*L)) = G/12 := by
    push_cast
    have : (L:ℝ) ≠ 0 := L0.ne'
    rw [mul_div_assoc',div_eq_div_iff (by positivity) (by norm_num)]; ring
  rw [e] at d
  have G0 : 0 ≤ G := by
    have t := (sq_nonneg _).trans (hG (n-1) (by
      have : 1 ≤ n := by omega
      unfold site; push_cast [this]
      have : (1:ℝ) ≤ L := by exact_mod_cast hL
      rw [abs_le]; constructor <;> linarith))
    rw [le_div_iff₀ L0,zero_mul] at t; exact t
  change _ ≤ _+_ 
  change 1/24*S - _ ≤ _ at d
  linarith

end SignLaws.Fix
