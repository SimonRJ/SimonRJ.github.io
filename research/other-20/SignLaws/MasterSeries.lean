import SignLaws.MasterKernel
import Hopkins.TCReady

/-!
# The logarithm of the interaction of core and added nodes

For any number of added nodes in a fixed smaller disk the correction of the traces and
the product over all pairs is the exponential of the phases at the added nodes and of
one coupling term, up to an error bounded by the variance of the core.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter
open scoped Topology

variable {N : ℕ}

/-- One half of the square of the power sum, for any finite family of nodes. -/
def coupleKernel {ι : Type*} [Fintype ι] (k : ℕ) (w : ι → ℂ) : ℂ := -(1/2 : ℂ) * (∑ i, w i ^ k) ^ 2

def couple {ι : Type*} [Fintype ι] (a : ℕ → ℝ) (w : ι → ℂ) : ℂ :=
  ∑' k, (a k : ℂ) * coupleKernel k w

/-- The exponent without the error. -/
def principal {ι : Type*} [Fintype ι] (f : ℕ → ℕ) (r : ℝ) (w : ι → ℂ) : ℂ :=
  (∑ i, (r:ℂ)*columnPhase f r (w i)) + couple (columnCouplingCoeff f r) w

theorem tail_trace {a : ℝ} {w : Fin N → ℂˣ} (hw : ∀ v, ‖(w v:ℂ)‖ ≤ a) (k : ℕ) :
    ‖tracePower w k‖ ≤ N * a^k := by
  unfold tracePower
  apply (norm_sum_le _ _).trans
  simpa using (sum_le_sum (s := univ) (fun i _ =>
    show ‖(w i:ℂ)^k‖ ≤ a^k by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hw i) k))

theorem scalar {A a b F r V : ℝ} {k f : ℕ} {p R : ℂ} (hA : 0 < A) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hab : a*b^2 < 1) (hF : 0 ≤ F) (hr : 4*A ≤ r) (hV : 0 ≤ V)
    (hf : (f:ℝ) ≤ F*r^2) (hp : ‖p‖ ≤ A*a^k) (hR : r ≤ 2*b^k*‖R‖)
    (hR' : ‖R-(r:ℂ)‖ ≤ (k:ℝ)^2*b^k*V) :
    ‖p/R‖ ≤ 1/2 ∧
    ‖(f:ℂ)*(Complex.log (1+p/R) - (p/(r:ℂ) - (p/(r:ℂ))^2/2))‖ ≤
      (16*A^3*F/r)*(a*b^2)^k + (4*A*F*V)*((k:ℝ)^2*(a*b^2)^k) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hr0 : 0 < r := by linarith only [hr,hA]
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hR0 : 0 < ‖R‖ := pos_of_mul_pos_right (hr0.trans_le hR) (by positivity)
  have hRne : R ≠ 0 := norm_pos_iff.mp hR0
  have hab' : a*b ≤ a*b^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hb]) ha
  have ha1 : a ≤ 1 :=
    ((le_mul_of_one_le_right ha hb).trans hab').trans hab.le
  have hzk := pow_le_one₀ (show 0 ≤ a*b^2 by positivity) hab.le (n := k)
  have hx : ‖p/R‖ ≤ 2*A*(a*b)^k/r := by
    rw [norm_div,div_le_div_iff₀ hR0 hr0,mul_pow]
    calc
      _ ≤ A*a^k * (2*b^k * ‖R‖) := mul_le_mul hp hR hr0.le (by positivity)
      _ = _ := by ring
  have hx' : ‖p/R‖ ≤ 1/2 := by
    apply hx.trans
    rw [div_le_iff₀ hr0]
    have := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hab' k).trans hzk)
      (by positivity : 0 ≤ 2*A)
    linarith only [hr,this]
  have hy : ‖p/(r:ℂ)‖ ≤ 1/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr0.le,div_le_iff₀ hr0]
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ ha ha1 (n := k)) hA.le
    linarith only [hr,hp,this,hA]
  have hcub : ‖p/R‖^3 ≤ 8*A^3*(a*b^2)^k / r^3 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hx 3).trans ?_
    rw [div_pow,mul_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [show (2*A)^3=8*A^3 by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ha2 : (a*b)^k ≤ 1 := (pow_le_pow_left₀ (by positivity) hab' k).trans hzk
    exact (pow_le_of_le_one (by positivity) ha2 (by decide : 3 ≠ 0)).trans
      (pow_le_pow_left₀ (by positivity) hab' k)
  have herr : ‖p/R - p/(r:ℂ)‖ ≤ 2*A * (a*b^2)^k * (k:ℝ)^2 * V / r^2 := by
    rw [show p/R - p/(r:ℂ) = (p/R)*((r:ℂ)-R)/(r:ℂ) by field_simp; ring,
      norm_div,norm_mul,norm_sub_rev,mul_comm ‖p / R‖,Complex.norm_real,Real.norm_of_nonneg hr0.le]
    refine (div_le_div_of_nonneg_right (mul_le_mul hR' hx (norm_nonneg _) (mul_nonneg (by positivity) hV))
      hr0.le).trans_eq ?_
    rw [mul_pow,mul_pow,pow_right_comm b 2 k]
    field_simp
    ring
  refine ⟨hx',?_⟩
  rw [norm_mul,Complex.norm_natCast]
  refine (mul_le_mul hf (tc_log_bound hx' hy) (norm_nonneg _) (by positivity)).trans ?_
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hcub (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left herr (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ F*r^2)).trans_eq
  field_simp
  ring

theorem couple_finite {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k, n < k → f k = 0)
    (r : ℝ) (w : Fin N → ℂˣ) :
    couple (columnCouplingCoeff f r) (fun i => (w i:ℂ)) =
      -(∑ k ∈ range n, (f (k+1):ℂ)*((tracePower w (k+1)/(r:ℂ))^2/2)) := by
  let a (k : ℕ) := (columnCouplingCoeff f r k : ℂ)*coupleKernel k (fun i => (w i:ℂ))
  have hs : HasSum a (∑ k ∈ range n, a (k+1)) := by
    have hs := hasSum_sum_of_ne_finset_zero (s := range (n+1)) (f := a)
      (fun k hk => by
        have := hf k (Nat.le_of_not_gt (fun h => hk (mem_range.mpr h)))
        simp [a,columnCouplingCoeff_eq,this])
    have h0 : a 0 = 0 := by simp [a,columnCouplingCoeff_eq]
    rwa [sum_range_succ',h0,add_zero] at hs
  change ∑' k, a k = _
  rw [hs.tsum_eq,← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  simp only [a,columnCouplingCoeff_eq,Nat.succ_ne_zero,if_false,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_pow,tracePower,coupleKernel,div_pow]
  ring

theorem principal_finite {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k, n < k → f k = 0)
    {r : ℝ} (hr : 0 < r) {w : Fin N → ℂˣ} (hw : ∀ i, ‖(w i:ℂ)‖ < 1) :
    principal f r (fun i => (w i:ℂ)) =
      (∑ i, (r:ℂ)*Complex.log (1-(w i:ℂ))) +
      ∑ k ∈ range n, (f (k+1):ℂ)*(tracePower w (k+1)/(r:ℂ) - (tracePower w (k+1)/(r:ℂ))^2/2) := by
  unfold principal
  simp_rw [fun i => tc_column_phase hf hr (hw i)]
  rw [couple_finite hf, sum_add_distrib,add_assoc,add_right_inj,sum_comm,
    ← sub_eq_add_neg,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [mul_sub,tracePower,sum_div,mul_sum]

section Cross
variable {d : ℕ} {y : Fin d → ℂˣ} {w : Fin N → ℂˣ} {a b : ℝ}

private def major (a b : ℝ) (k : ℕ) := ((k:ℝ)+1)^2 * (a*b)^k * b^2

private def crossSum (a b : ℝ) := ∑' k, major a b k

private theorem crossSum_nonneg (ha : 0 ≤ a) (hb : 1 ≤ b) : 0 ≤ crossSum a b := by
  have h : 0 ≤ b := zero_le_one.trans hb
  exact tsum_nonneg (fun k => by unfold major; positivity)

private theorem major_summable (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b < 1) :
    Summable (major a b) := by
  have h : 0 ≤ a*b := mul_nonneg ha (zero_le_one.trans hb)
  have h' : ‖a*b‖ < 1 := (Real.norm_of_nonneg h).trans_lt hab
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 h'
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 h').mul_left 2
  have h₀ := summable_geometric_of_lt_one h hab
  refine (((h₂.add h₁).add h₀).mul_right (b^2)).congr ?_
  intro k
  unfold major
  ring

private def logError (y : Fin d → ℂˣ) (z : ℂ) :=
  (∑ i, Complex.log (1-z/(y i:ℂ))) - (d:ℂ) * Complex.log (1-z)

private theorem log_sum {z : ℂ}
    (hz : ‖z‖ < 1) (hy : ∀ i, ‖z/(y i:ℂ)‖ < 1) :
    HasSum (fun k : ℕ => (z^k / k) * ((d:ℂ) - tracePower (fun i => (y i)⁻¹) k))
      (logError y z) := by
  have h₁ := (Complex.hasSum_taylorSeries_neg_log hz).mul_left (d:ℂ)
  have h₂ : HasSum (fun k : ℕ => ∑ i, (z/(y i:ℂ))^k / k)
      (∑ i, -Complex.log (1-z/(y i:ℂ))) :=
    hasSum_sum fun i _ => Complex.hasSum_taylorSeries_neg_log (hy i)
  have h := h₁.sub h₂
  rw [Finset.sum_neg_distrib,mul_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg] at h
  apply h.congr_fun
  intro k
  rw [mul_sub,tracePower,Finset.mul_sum,mul_comm _ (d:ℂ)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Units.val_inv_eq_inv_val,inv_pow,div_pow]
  ring

private theorem log_bound (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b < 1)
    (hy : ∀ i, ‖(y i : ℂ)⁻¹‖ ≤ b) (hm : tracePower y 1 = (d:ℂ))
    {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖logError y z‖ ≤ crossSum a b * ∑ i, ‖(y i:ℂ)-1‖^2 := by
  have hz' := hz.trans_lt ((le_mul_of_one_le_right ha hb).trans_lt hab)
  have hh (i : Fin d) : ‖z/(y i:ℂ)‖ < 1 := by
    rw [div_eq_mul_inv,norm_mul]
    exact (mul_le_mul hz (hy i) (norm_nonneg _) ha).trans_lt hab
  apply (log_sum hz' hh).norm_le_of_bounded
    ((major_summable ha hb hab).hasSum.mul_right _)
  intro k
  have h₁ : ‖z^k / (k:ℂ)‖ ≤ a^k := by
    rw [norm_div,norm_pow,Complex.norm_natCast]
    rcases k.eq_zero_or_pos with rfl|hk
    · simp
    exact (div_le_self (by positivity) (Nat.one_le_cast.mpr hk)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz _)
  rw [norm_mul,norm_sub_rev]
  exact (mul_le_mul h₁ (tc_trace_inv_bound hb hy hm k) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [major,mul_pow,pow_add]; ring)

private theorem cross_bound (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b < 1)
    (hy : ∀ i, ‖(y i : ℂ)⁻¹‖ ≤ b) (hm : tracePower y 1 = (d:ℂ))
    (hw : ∀ v, ‖(w v : ℂ)‖ ≤ a) :
    ∃ E : ℂ, crossProduct y w = Complex.exp ((d:ℂ) * (∑ v, Complex.log (1-(w v : ℂ))) + E) ∧
      ‖E‖ ≤ (N*crossSum a b) * tcVariance y := by
  refine ⟨∑ v, logError y (w v),?_,?_⟩
  · rw [crossProduct,Finset.mul_sum,← Finset.sum_add_distrib,Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [logError,add_sub_cancel,Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hn : ‖(w v:ℂ)/(y i:ℂ)‖ < 1 := by
      rw [div_eq_mul_inv,norm_mul]
      exact (mul_le_mul (hw v) (hy i) (norm_nonneg _) ha).trans_lt hab
    have hne : 1 - (w v : ℂ) / (y i : ℂ) ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he,norm_one] at hn
      exact lt_irrefl _ hn
    exact (Complex.exp_log hne).symm
  · apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (s := Finset.univ) (fun v _ => log_bound ha hb hab hy hm (hw v))).trans_eq
    simp [tcVariance,mul_assoc]

private theorem geometric_le {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (n m : ℕ) :
    ∑ k ∈ range n, ((k+1:ℕ):ℝ)^m * t^(k+1) ≤ tcGeometric t m := by
  have h := summable_pow_mul_geometric_of_norm_lt_one m (show ‖t‖ < 1 by
    rwa [Real.norm_of_nonneg ht])
  exact ((summable_nat_add_iff 1).mpr h).sum_le_tsum _ (fun _ _ => by positivity)

/-- The constant in the error of the exponent. -/
def errorCost (N : ℕ) (a b F : ℝ) :=
  16*(N:ℝ)^3*F*tcGeometric (a*b^2) 0 + 4*N*F*tcGeometric (a*b^2) 2 + N*crossSum a b

theorem errorCost_nonneg {F : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hF : 0 ≤ F) :
    0 ≤ errorCost N a b F := by
  have h : 0 ≤ a*b^2 := by positivity
  have h0 := tcGeometric_nonneg h 0
  have h2 := tcGeometric_nonneg h 2
  have h3 := crossSum_nonneg ha hb
  unfold errorCost
  positivity

private def taylor (f : ℕ → ℕ) (r : ℝ) (w : Fin N → ℂˣ) (k : ℕ) : ℂ :=
  (f k:ℂ) * (tracePower w k/(r:ℂ) - (tracePower w k/(r:ℂ))^2/2)

private theorem trace_log {n : ℕ} {F : ℝ} {f : ℕ → ℕ} (hN : 0 < N) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (hab : a*b^2 < 1) (hF : 0 ≤ F)
    (hd : 4*(N:ℝ) ≤ (d:ℝ)) (hf : ∀ k, 1 ≤ k → (f k:ℝ) ≤ F*(d:ℝ)^2)
    (hy : ∀ i, ‖(y i:ℂ)‖ ≤ b) (hm : tracePower y 1 = (d:ℂ))
    (hw : ∀ v, ‖(w v:ℂ)‖ ≤ a)
    (hr : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → (d:ℝ) ≤ 2*b^k*‖tracePower y k‖) :
    ∃ E : ℂ, traceCorrection n f y w =
       Complex.exp ((∑ k ∈ range n, taylor f d w (k+1)) + E) ∧
       ‖E‖ ≤ (16*(N:ℝ)^3*F/d)*tcGeometric (a*b^2) 0 +
             (4*N*F*tcVariance y)*tcGeometric (a*b^2) 2 := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  let t := a*b^2
  let A := 16*(N:ℝ)^3*F/d
  let B := 4*N*F*tcVariance y
  let l (k : ℕ) := (f k:ℂ)*Complex.log (1+tracePower w k/tracePower y k)
  have hV := tcVariance_nonneg y
  have ht : 0 ≤ t := by unfold t; positivity
  have hp : ∀ k ∈ range n, f (k+1) ≠ 0 →
      ‖tracePower w (k+1)/tracePower y (k+1)‖ ≤ 1/2 ∧
      ‖l (k+1) - taylor f d w (k+1)‖ ≤
        A*t^(k+1) + B*(((k+1:ℕ):ℝ)^2*t^(k+1)) := by
    intro k hk hn
    unfold l taylor
    rw [← mul_sub]
    apply scalar hN' ha hb hab hF hd hV (hf _ (Nat.succ_pos k)) (tail_trace hw _)
      (hr _ (Nat.succ_pos k) (mem_range.mp hk) hn)
    simpa only [Complex.ofReal_natCast] using tc_trace_bound hb hy hm (k+1)
  refine ⟨∑ k ∈ range n, (l (k+1) - taylor f d w (k+1)),?_,?_⟩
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
        ‖l (k+1) - taylor f d w (k+1)‖ ≤
        A*t^(k+1) + B*(((k+1:ℕ):ℝ)^2*t^(k+1)) := by
      by_cases hz : f (k+1) = 0
      · simp only [l,taylor,hz,Nat.cast_zero,zero_mul,sub_zero,norm_zero]
        unfold A B
        positivity
      exact (hp k hk hz).2
    apply (sum_le_sum hu).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    have h0 := geometric_le ht hab n 0
    simp only [pow_zero,one_mul] at h0
    exact add_le_add (mul_le_mul_of_nonneg_left h0 (by unfold A; positivity))
      (mul_le_mul_of_nonneg_left (geometric_le ht hab n 2) (by unfold B; positivity))

/-- One bound on a fixed polydisk for any number of added nodes. -/
theorem interaction {n : ℕ} {F : ℝ} {f : ℕ → ℕ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b^2 < 1)
    (hF : 0 ≤ F) (hd1 : 1 ≤ d)
    (hd : 4*(N:ℝ) ≤ (d:ℝ)) (hn : ∀ k, n < k → f k = 0)
    (hf : ∀ k, 1 ≤ k → (f k:ℝ) ≤ F*(d:ℝ)^2)
    (hy : ∀ i, ‖(y i:ℂ)‖ ≤ b) (hy' : ∀ i, ‖(y i:ℂ)⁻¹‖ ≤ b)
    (hm : tracePower y 1 = (d:ℂ)) (hw : ∀ v, ‖(w v:ℂ)‖ ≤ a)
    (hr : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → (d:ℝ) ≤ 2*b^k*‖tracePower y k‖) :
    ∃ E : ℂ, traceCorrection n f y w * crossProduct y w =
        Complex.exp (principal f d (fun i => (w i:ℂ))) * Complex.exp E ∧
      ‖E‖ ≤ errorCost N a b F * (tcVariance y + 1/d) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    refine ⟨0,?_,?_⟩
    · simp [traceCorrection,tracePower,crossProduct,principal,couple,coupleKernel]
    · rw [norm_zero]
      exact mul_nonneg (errorCost_nonneg ha hb hF) (add_nonneg (tcVariance_nonneg y) (by positivity))
  have h₁ : a*b < 1 := (mul_le_mul_of_nonneg_left (by nlinarith : b ≤ b^2) ha).trans_lt hab
  have h₂ : a < 1 := (le_mul_of_one_le_right ha hb).trans_lt h₁
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd1
  obtain ⟨e,he,he'⟩ := trace_log hN ha hb hab hF hd hf hy hm hw hr
  obtain ⟨g,hg,hg'⟩ := cross_bound ha hb h₁ hy' hm hw
  refine ⟨e+g,?_,?_⟩
  · rw [he,hg,principal_finite hn hp (fun i => (hw i).trans_lt h₂),
      ← Complex.exp_add,← Complex.exp_add,← Finset.mul_sum,Complex.ofReal_natCast]
    unfold taylor
    push_cast
    congr 1
    ring
  · have h0 := tcGeometric_nonneg (by positivity : 0 ≤ a*b^2) 0
    have h2 := tcGeometric_nonneg (by positivity : 0 ≤ a*b^2) 2
    have hh := crossSum_nonneg ha hb
    have hV := tcVariance_nonneg y
    apply (norm_add_le _ _).trans
    apply (add_le_add he' hg').trans
    unfold errorCost
    rw [div_eq_mul_inv,one_div]
    have h3 : 0 ≤ N*crossSum a b * (d:ℝ)⁻¹ := by positivity
    have h4 : 0 ≤ 4*N*F*tcGeometric (a*b^2) 2 * (d:ℝ)⁻¹ := by positivity
    have h5 : 0 ≤ 16*(N:ℝ)^3*F*tcGeometric (a*b^2) 0 * tcVariance y := by positivity
    linarith only [h3,h4,h5]

end Cross
end SignLaws.Master
