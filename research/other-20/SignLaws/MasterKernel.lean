import SignLaws.MasterLaurent
import Hopkins.CoreSym
import Hopkins.TCTruncate

/-!
# The coefficient of a row with any added parts

The parts of the core and the added parts have separate nodes. The integral over the
nodes of the added parts is a function of the nodes of the core. It does not depend on
the rule. It is bounded on small circles, and long cycles leave it.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter
open scoped Topology

variable {d N : ℕ}

/-- The factors of the integrand that contain nodes of the added parts. -/
def rest (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) : ℂ :=
  targetProduct T w * weylProduct w * crossProduct z w *
    ∏ k ∈ range n, (tracePower z (k+1) + tracePower w (k+1)) ^ f (k+1)

theorem rest_laur (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) :
    Laur (fun w : Fin N → ℂˣ => rest T n f z w) := by
  unfold rest
  exact (((Laur.target T).mul .weyl).mul (.cross z)).mul
    (.prod _ fun k _ => ((Laur.const _).add (.trace _)).pow _)

theorem joint_split (H T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ)
    (hl : H.length = d) :
    targetProduct (H++T) (Fin.append z w) * weylProduct (Fin.append z w) *
      corePowers n f (Fin.append z w) =
      targetProduct H z * weylProduct z * rest T n f z w := by
  rw [targetProduct_append _ _ _ _ hl,weylProduct_append,corePowers]
  simp only [tracePower_append,rest]
  ring

attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

/-- The integral over the nodes of the added parts, on unit circles. -/
def inner (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) : ℂ :=
  ∫ x, rest T n f z (coreNodes (d := T.length) (fun _ => 1) x) ∂coreMeasure T.length

variable {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
    {μ : Measure Ω} {ν : Measure Υ}

theorem inner_rule (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    {W : Υ → Fin T.length → ℂˣ} {K : Υ → ℂ} (hw : CoreMoments ν W K) :
    inner T n f z = ∫ y, K y * rest T n f z (W y) ∂ν := by
  have := (rules_agree (rest_laur T n f z) (core_moments (d := T.length) (fun _ => 1)) hw).2.2
  simpa only [one_mul] using this

theorem inner_rule' {T : List ℕ} (hl : T.length = N) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ} (hw : CoreMoments ν W K) :
    inner T n f z = ∫ y, K y * rest T n f z (W y) ∂ν := by
  subst hl
  exact inner_rule T n f z hw

theorem rest_reindex (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ)
    (π : Equiv.Perm (Fin d)) : rest T n f (z ∘ π) w = rest T n f z w := by
  simp only [rest,crossProduct_reindex,tracePower_reindex]

theorem inner_reindex (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    (π : Equiv.Perm (Fin d)) : inner T n f (z ∘ π) = inner T n f z := by
  simp only [inner,rest_reindex]

/-- The averaged core factor times the inner integral gives the coefficient. -/
theorem extraction [SFinite μ] (A : Layout) (T : List ℕ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    (hH : 0 < A.H.length)
    {Z : Ω → Fin A.H.length → ℂˣ} {J : Ω → ℂ} (hz : CoreMoments μ Z J) :
    Integrable (fun x => J x * (coreWeyl A (Z x) * inner T n f (Z x))) μ ∧
    (∫ x, J x * (coreWeyl A (Z x) * inner T n f (Z x)) ∂μ) =
      (Character.value n (A.H++T) f : ℂ) := by
  let V := coreNodes (d := T.length) (fun _ => 1)
  have hv : CoreMoments (coreMeasure T.length) V (fun _ => 1) := core_moments _
  let F := fun y : Fin A.H.length → ℂˣ => targetProduct A.H y * weylProduct y * inner T n f y
  have key (π : Equiv.Perm (Fin A.H.length)) : Integrable (fun x => J x * F (Z x ∘ π)) μ ∧
      (∫ x, J x * F (Z x ∘ π) ∂μ) = (Character.value n (A.H++T) f : ℂ) := by
    have hj := join_rules (hz.reindex π) hv
    have lau : Laur (fun y : Fin (A.H.length + T.length) → ℂˣ => targetProduct (A.H++T) y *
        weylProduct y * corePowers n f y) :=
      ((Laur.target _).mul .weyl).mul (.prod _ fun k _ => (Laur.trace _).pow _)
    have hi := rule_integrable lau hj
    have hc := character_rule (A.H++T) n hn f List.length_append (by omega) hj
    have e (x : Ω × CoreTorus T.length) : J x.1 * 1 * (targetProduct (A.H++T) (Fin.append (Z x.1 ∘ π) (V x.2)) *
        weylProduct (Fin.append (Z x.1 ∘ π) (V x.2)) * corePowers n f (Fin.append (Z x.1 ∘ π) (V x.2))) =
        J x.1 * (targetProduct A.H (Z x.1 ∘ π) * weylProduct (Z x.1 ∘ π) *
          rest T n f (Z x.1 ∘ π) (V x.2)) := by
      rw [joint_split _ _ _ _ _ _ rfl,mul_one]
    simp only [e] at hi hc
    have a := hi.integral_prod_left
    have b := integral_prod _ hi
    simp only [integral_const_mul] at a b
    exact ⟨a,b.symm.trans hc⟩
  have e (z : Fin A.H.length → ℂˣ) : coreWeyl A z * inner T n f z = coreAvg A F z := by
    simp only [coreWeyl,coreAvg,F,inner_reindex,mul_assoc,Finset.sum_mul]
  simp only [e]
  exact ⟨coreAvg_integrable _ _ (fun π _ => (key π).1),coreAvg_integral _ _ (fun π _ => key π)⟩

section Bounds
variable {ρ : ℝ}

theorem target_radius (T : List ℕ) (w : Fin N → ℂˣ) (hl : T.length = N)
    (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) : ‖targetProduct T w‖ = (ρ^T.sum)⁻¹ := by
  have ht : (∑ i : Fin N, T[i.val]?.getD 0) = T.sum := by
    subst hl
    rw [← List.sum_ofFn]
    have e : (fun i : Fin T.length => T[i.val]?.getD 0) = T.get := by
      funext i
      simp [List.getElem?_eq_getElem i.isLt]
    rw [e,List.ofFn_get]
  simp only [targetProduct,Character.target,Int.ofNat_eq_coe,zpow_neg,zpow_natCast,norm_prod,
    norm_inv,norm_pow,hw,prod_inv_distrib,prod_pow_eq_pow_sum,ht]

theorem weyl_radius (w : Fin N → ℂˣ) (hρ : 0 < ρ) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖weylProduct w‖ ≤ 2^(N*N) := by
  have h (j : ℕ) (hj : j < N) : ‖coord w j‖ = ρ := by rw [coord,dif_pos hj,hw]
  unfold weylProduct
  simp only [norm_prod]
  calc
    _ ≤ ∏ j ∈ range N, (2:ℝ)^N := by
      refine prod_le_prod (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _) ?_
      intro j hj
      have hj' := mem_range.mp hj
      have hle (i : ℕ) (hi : i ∈ range j) : ‖1-coord w j/coord w i‖ ≤ 2 := by
        apply (norm_sub_le _ _).trans
        rw [norm_one,norm_div,h j hj',h i ((mem_range.mp hi).trans hj'),div_self hρ.ne']
        norm_num
      refine (prod_le_prod (fun _ _ => norm_nonneg _) hle).trans ?_
      rw [prod_const,card_range]
      exact pow_le_pow_right₀ (by norm_num) hj'.le
    _ = _ := by rw [prod_const,card_range,← pow_mul]

theorem cross_radius (z : Fin d → ℂˣ) (w : Fin N → ℂˣ)
    (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖crossProduct z w‖ ≤ (1+ρ*2)^(N*d) := by
  have hle (j : Fin N) (i : Fin d) : ‖1-(w j:ℂ)/(z i:ℂ)‖ ≤ 1+ρ*2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,div_eq_mul_inv,norm_mul,← hw j]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz _) (norm_nonneg _))
  simp only [crossProduct,norm_prod]
  have ht := prod_le_prod (s := univ) (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _)
    (fun (j : Fin N) _ => prod_le_prod (s := univ)
      (fun _ _ => norm_nonneg _) (fun i _ => hle j i))
  simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm d N] using ht

theorem trace_radius (w : Fin N → ℂˣ) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) (k : ℕ) :
    ‖tracePower w k‖ ≤ N*ρ^k := by
  unfold tracePower
  apply (norm_sum_le _ _).trans_eq
  simp [norm_pow, hw]

theorem front_radius (T : List ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) (hl : T.length = N)
    (hρ : 0 < ρ) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖targetProduct T w * weylProduct w * crossProduct z w‖ ≤
      (ρ^T.sum)⁻¹ * 2^(N*N) * (1+ρ*2)^(N*d) := by
  rw [norm_mul,norm_mul,target_radius T w hl hw]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (weyl_radius w hρ hw) (by positivity))
    (cross_radius z w hz hw) (norm_nonneg _) (by positivity)

theorem rest_radius (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ)
    (hl : T.length = N) (hρ : 0 < ρ) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖rest T n f z w‖ ≤ (ρ^T.sum)⁻¹ * 2^(N*N) * (1+ρ*2)^(N*d) *
        ∏ k ∈ range n, (‖tracePower z (k+1)‖ + N*ρ^(k+1))^(f (k+1)) := by
  rw [rest,norm_mul,norm_prod]
  refine mul_le_mul (front_radius T z w hl hρ hz hw) (prod_le_prod (fun _ _ => norm_nonneg _) ?_)
    (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  intro k _
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add le_rfl (trace_radius w hw _))) _

/-- Circles of any radius. -/
theorem circle_rule (hρ : 0 < ρ) : ∃ W : CoreTorus N → Fin N → ℂˣ,
    CoreMoments (coreMeasure N) W (fun _ => 1) ∧ ∀ x i, ‖(W x i:ℂ)‖ = ρ := by
  refine ⟨coreNodes (fun _ => Units.mk0 (ρ:ℂ) (Complex.ofReal_ne_zero.mpr hρ.ne')),
    core_moments _,fun x i => ?_⟩
  rw [coreNodes,Units.val_mk0,norm_mul,fourier_one,Circle.norm_coe,mul_one]
  exact (Complex.norm_real _).trans (Real.norm_of_nonneg hρ.le)

theorem inner_radius (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    (hρ : 0 < ρ) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) :
    ‖inner T n f z‖ ≤ (ρ^T.sum)⁻¹ * 2^(T.length*T.length) * (1+ρ*2)^(T.length*d) *
        ∏ k ∈ range n, (‖tracePower z (k+1)‖ + T.length*ρ^(k+1))^(f (k+1)) := by
  obtain ⟨W,hW,nr⟩ := circle_rule (N := T.length) hρ
  rw [inner_rule T n f z hW]
  have := norm_integral_le_of_norm_le_const (μ := coreMeasure T.length)
    (Filter.Eventually.of_forall fun x => (by
      rw [one_mul]; exact rest_radius T n f z (W x) rfl hρ hz (nr x)) :
      ∀ᵐ x ∂coreMeasure T.length, ‖1 * rest T n f z (W x)‖ ≤ _)
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using this

end Bounds

private theorem pow_near (a : ℂ) (B : ℝ) (hB : 0 ≤ B) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ b : ℂ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖b‖ ≤ B*t → ‖(a+b)^m‖ ≤ C ∧ ‖(a+b)^m - a^m‖ ≤ C*t := by
  induction m with
  | zero => exact ⟨1,zero_le_one,fun b t t0 _ _ => by simpa using t0⟩
  | succ m ih =>
    obtain ⟨C,C0,h⟩ := ih
    refine ⟨C*(‖a‖+B)+‖a‖^m*B + C*(‖a‖+B),by positivity,fun b t t0 t1 hb => ?_⟩
    obtain ⟨x,y⟩ := h b t t0 t1 hb
    have hs : ‖a+b‖ ≤ ‖a‖+B := (norm_add_le _ _).trans
      (add_le_add le_rfl (hb.trans (mul_le_of_le_one_right hB t1)))
    have p1 : 0 ≤ ‖a‖^m*B := by positivity
    have p2 : 0 ≤ C*(‖a‖+B) := by positivity
    constructor
    · rw [pow_succ,norm_mul]
      exact (mul_le_mul x hs (norm_nonneg _) C0).trans (by linarith)
    · have e : (a+b)^(m+1) - a^(m+1) = ((a+b)^m - a^m)*(a+b) + a^m*b := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_pow]
      have q1 := mul_le_mul y hs (norm_nonneg _) (by positivity)
      have q2 := mul_le_mul_of_nonneg_left hb (pow_nonneg (norm_nonneg a) m)
      nlinarith [mul_nonneg p2 t0]

private theorem prod_near (a : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (m : ℕ → ℕ) (s : Finset ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ → ℂ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (∀ k ∈ s, m k ≠ 0 → ‖b k‖ ≤ B*t) →
      ‖∏ k ∈ s, (a k+b k)^m k‖ ≤ C ∧ ‖∏ k ∈ s, (a k+b k)^m k - ∏ k ∈ s, a k^m k‖ ≤ C*t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_le_one,fun b t t0 _ _ => by simpa using t0⟩
  | @insert j s hj ih =>
    obtain ⟨C,C0,h⟩ := ih
    obtain ⟨E,E0,g⟩ := pow_near (a j) B hB (m j)
    let P := ‖a j^m j‖
    refine ⟨E*C+P*C,by positivity,fun b t t0 t1 hb => ?_⟩
    rw [Finset.forall_mem_insert] at hb
    obtain ⟨x,y⟩ := h b t t0 t1 hb.2
    have g' : ‖(a j+b j)^m j‖ ≤ E ∧ ‖(a j+b j)^m j - a j^m j‖ ≤ E*t := by
      by_cases hz : m j = 0
      · have := g 0 t t0 t1 (by simpa using mul_nonneg hB t0)
        simpa [hz] using this
      · exact g _ t t0 t1 (hb.1 hz)
    have p : 0 ≤ P*C := by positivity
    rw [prod_insert hj,prod_insert hj]
    constructor
    · rw [norm_mul]
      exact (mul_le_mul g'.1 x (norm_nonneg _) E0).trans (by linarith)
    · have e : (a j+b j)^m j * ∏ k ∈ s, (a k+b k)^m k - a j^m j * ∏ k ∈ s, a k^m k =
        ((a j+b j)^m j - a j^m j) * ∏ k ∈ s, (a k+b k)^m k +
          a j^m j * (∏ k ∈ s, (a k+b k)^m k - ∏ k ∈ s, a k^m k) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have q1 := mul_le_mul g'.2 x (norm_nonneg _) (by positivity)
      have q2 := mul_le_mul_of_nonneg_left y (norm_nonneg (a j^m j))
      calc _ ≤ E*t*C + P*(C*t) := add_le_add q1 q2
        _ = _ := by ring

/-- Cycles longer than the total size of the added parts do not see the added nodes. -/
theorem inner_truncate (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) {D : ℕ}
    (hD : T.sum ≤ D) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) :
    inner T n f z = inner T n (lowProfile D f) z * corePowers n (highProfile D f) z := by
  obtain ⟨C,C0,hC⟩ := prod_near (fun k => tracePower z (k+1)) T.length (Nat.cast_nonneg _)
    (fun k => highProfile D f (k+1)) (range n)
  let L := ∏ k ∈ range n, (‖tracePower z (k+1)‖ + T.length)^(lowProfile D f (k+1))
  let G := 2^(T.length*T.length) * 3^(T.length*d) * L * C
  have G0 : 0 ≤ G := by unfold G L; positivity
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hlim : Tendsto (fun ρ : ℝ => G * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).const_mul G
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ρ hρ hρ'
  change 0 < ρ at hρ
  change ρ < 1 at hρ'
  obtain ⟨W,hW,nr⟩ := circle_rule (N := T.length) hρ
  rw [inner_rule T n f z hW,inner_rule T n _ z hW,← integral_mul_const,
    ← integral_sub (rule_integrable (rest_laur T n f z) hW)
      ((rule_integrable (rest_laur T n _ z) hW).mul_const _)]
  have pt (x) : ‖1 * rest T n f z (W x) -
      1 * rest T n (lowProfile D f) z (W x) * corePowers n (highProfile D f) z‖ ≤ G*ρ := by
    let w := W x
    let q (k : ℕ) := tracePower z (k+1) + tracePower w (k+1)
    have sp : ∏ k ∈ range n, q k^f (k+1) = (∏ k ∈ range n, q k^lowProfile D f (k+1)) *
        ∏ k ∈ range n, q k^highProfile D f (k+1) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun k _ => ?_
      by_cases h : k+1 ≤ D <;> simp [lowProfile,highProfile,h]
    have e : 1 * rest T n f z w - 1 * rest T n (lowProfile D f) z w * corePowers n (highProfile D f) z =
        (targetProduct T w * weylProduct w * crossProduct z w) *
          (∏ k ∈ range n, q k^lowProfile D f (k+1)) *
          (∏ k ∈ range n, q k^highProfile D f (k+1) -
            ∏ k ∈ range n, tracePower z (k+1)^highProfile D f (k+1)) := by
      unfold rest corePowers
      rw [sp]
      ring
    have h1 := front_radius T z w rfl hρ hz (nr x)
    have h2 : ‖∏ k ∈ range n, q k^lowProfile D f (k+1)‖ ≤ L := by
      rw [norm_prod]
      refine prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) _
      exact (trace_radius w (nr x) _).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hρ.le hρ'.le))
    have h3 := (hC (fun k => tracePower w (k+1)) (ρ^(D+1)) (by positivity)
      (pow_le_one₀ hρ.le hρ'.le) (fun k _ hk => by
        refine (trace_radius w (nr x) _).trans
          (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        apply pow_le_pow_of_le_one hρ.le hρ'.le
        by_contra! h
        exact hk (if_pos (by omega)))).2
    change ‖1 * rest T n f z w - 1 * rest T n (lowProfile D f) z w *
      corePowers n (highProfile D f) z‖ ≤ _
    rw [e,norm_mul,norm_mul]
    have h4 : (1+ρ*2)^(T.length*d) ≤ 3^(T.length*d) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h5 : (ρ^T.sum)⁻¹ * ρ^(D+1) ≤ ρ := by
      rw [inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm,← pow_succ]
      exact pow_le_pow_of_le_one hρ.le hρ'.le (by omega)
    have L0 : 0 ≤ L := by unfold L; positivity
    calc
      _ ≤ ((ρ^T.sum)⁻¹ * 2^(T.length*T.length) * 3^(T.length*d)) * L * (C*ρ^(D+1)) :=
        mul_le_mul (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) h2
          (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
      _ = G * ((ρ^T.sum)⁻¹ * ρ^(D+1)) := by unfold G; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 G0
  have := norm_integral_le_of_norm_le_const (μ := coreMeasure T.length)
    (Filter.Eventually.of_forall pt)
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using this

end SignLaws.Master
