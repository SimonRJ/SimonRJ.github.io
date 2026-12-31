import SignLaws.MasterStack

/-!
# The coupling for any number of nodes, and the estimate for the added rows

The exponential of the coupling is a bounded factor. At balanced nodes the power sums are
real, so its limit is positive. With this factor the list of clusters satisfies the
estimate that was needed near the saddle.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology Metric
open scoped ComplexConjugate

variable {N : ℕ}

theorem coupleKernel_bound {ρ : ℝ} {w : Fin N → ℂ} (hw : ∀ j, ‖w j‖ ≤ ρ) (k : ℕ) :
    ‖coupleKernel k w‖ ≤ (N:ℝ)^2/2 * (ρ^2)^k := by
  have hs : ‖∑ i, w i^k‖ ≤ N*ρ^k := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _i : Fin N, ρ^k := sum_le_sum fun i _ => by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hw i) k
      _ = _ := by simp
  rw [coupleKernel,norm_mul,norm_neg,norm_div,norm_one,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
  calc _ ≤ 1/2*(N*ρ^k)^2 := by gcongr
    _ = _ := by rw [← pow_mul,mul_comm 2 k,pow_mul]; ring

theorem couple_bound {f : ℕ → ℕ} {r F ρ : ℝ} (hF : 0 ≤ F) (hf : ∀ k, (f k:ℝ)/r^2 ≤ F) (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) {w : Fin N → ℂ} (hw : ∀ j, ‖w j‖ ≤ ρ) :
    ‖couple (columnCouplingCoeff f r) w‖ ≤ F*((N:ℝ)^2/2*(1-ρ^2)⁻¹) := by
  apply tsum_of_norm_bounded (((hasSum_geometric_of_lt_one (sq_nonneg ρ)
    (by nlinarith)).mul_left ((N:ℝ)^2/2)).mul_left F)
  intro k
  rw [norm_mul,Complex.norm_real]
  have hb : ‖columnCouplingCoeff f r k‖ ≤ F := by
    rw [columnCouplingCoeff_eq]
    split
    · rwa [norm_zero]
    · rw [Real.norm_of_nonneg (by positivity)]
      exact hf k
  exact mul_le_mul hb (coupleKernel_bound hw k) (norm_nonneg _) hF

theorem couple_limit {A : ℕ → ℕ → ℝ} {B : ℕ → ℝ} {F ρ : ℝ} (hA : ∀ k, Tendsto (fun i => A i k) atTop (𝓝 (B k)))
    (hF : ∀ᶠ i in atTop, ∀ k, ‖A i k‖ ≤ F) (h0 : 0 ≤ ρ) (h1 : ρ < 1) {w : ℕ → Fin N → ℂ} {v : Fin N → ℂ}
    (hw : ∀ j, Tendsto (fun i => w i j) atTop (𝓝 (v j))) (hb : ∀ᶠ i in atTop, ∀ j, ‖w i j‖ ≤ ρ) :
    Tendsto (fun i => couple (A i) (w i)) atTop (𝓝 (couple B v)) := by
  unfold couple
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => F*((N:ℝ)^2/2*(ρ^2)^k))
    (((summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)).mul_left _).mul_left F) ?_ ?_
  · intro k
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (hA k)).mul
    apply Tendsto.const_mul
    apply Tendsto.pow
    exact tendsto_finset_sum _ fun j _ => (hw j).pow k
  · filter_upwards [hF,hb] with i a b k
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (a k) (coupleKernel_bound b k) (norm_nonneg _) ((norm_nonneg _).trans (a k))

theorem couple_positive (B : ℕ → ℝ) {v : Fin N → ℂ} {π : Equiv.Perm (Fin N)}
    (hπ : ∀ j, v (π j) = conj (v j)) : ∃ c : ℝ, 0 < c ∧ Complex.exp (couple B v) = (c:ℂ) := by
  have re : conj (couple B v) = couple B v := by
    unfold couple
    rw [Complex.conj_tsum]
    refine tsum_congr fun k => ?_
    have hs : conj (∑ i, v i^k) = ∑ i, v i^k := by
      rw [map_sum,← Equiv.sum_comp π (fun i => v i^k)]
      simp only [map_pow,hπ]
    simp only [coupleKernel,map_mul,map_pow,hs,map_neg,map_div₀,map_one,Complex.conj_ofReal,map_ofNat]
  obtain ⟨t,ht⟩ := Complex.conj_eq_iff_real.mp re
  exact ⟨Real.exp t,Real.exp_pos t,by rw [ht,Complex.ofReal_exp]⟩

/-! ### The estimate for the added rows -/

variable {g : ℂ → ℂ} {k : ℝ → ℕ → ℕ} {r : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {l : List Part}

/-- The sign that comes from the last part one. -/
def oneSign (o : Bool) (δ : ℝ) : ℝ := if o then (if 0 < δ then 1 else -1) else 1

theorem oneSign_unit (o : Bool) (δ : ℝ) : oneSign o δ = 1 ∨ oneSign o δ = -1 := by
  unfold oneSign; split_ifs <;> simp

theorem level_ends (hr : Tendsto r atTop atTop) (o : Bool) {δ : ℝ} (hδ : o = true → δ ≠ 0)
    (h1 : Tendsto (fun i => (f i 1:ℝ)/(r i:ℝ)^2-1) atTop (𝓝 δ)) :
    (∀ᶠ i in atTop, 0 < oneSign o δ*level o (f i) (r i)) ∧
    Tendsto (fun i => Real.log |level o (f i) (r i)|/r i) atTop (𝓝 0) := by
  have rl : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  cases o
  · simp [oneSign,level]
  · have ne := hδ rfl
    have sg : ∀ᶠ i in atTop, 0 < oneSign true δ*((f i 1:ℝ)/(r i:ℝ)^2-1) := by
      unfold oneSign
      simp only [if_true]
      rcases lt_or_gt_of_ne ne with s | s
      · filter_upwards [h1.eventually_lt_const s] with i hi
        rw [if_neg (not_lt.mpr s.le)]; linarith
      · filter_upwards [h1.eventually_const_lt s] with i hi
        rw [if_pos s]; linarith
    refine ⟨?_,?_⟩
    · filter_upwards [sg,hr.eventually (eventually_gt_atTop 0)] with i hi r0
      have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
      simp only [level,if_true]
      linarith [mul_pos rp hi,show (r i:ℝ)*(oneSign true δ*((f i 1:ℝ)/(r i:ℝ)^2-1)) =
        oneSign true δ*((r i:ℝ)*((f i 1:ℝ)/(r i:ℝ)^2-1)) by ring]
    · have a1 := (((Real.continuousAt_log (abs_pos.mpr ne).ne').tendsto.comp h1.abs)).div_atTop rl
      have a2 := (log_ratio hr).add a1
      rw [add_zero] at a2
      refine a2.congr' ?_
      filter_upwards [sg,hr.eventually (eventually_gt_atTop 0)] with i hi r0
      have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
      have n0 : (f i 1:ℝ)/(r i:ℝ)^2-1 ≠ 0 := by
        intro q; rw [q,mul_zero] at hi; exact lt_irrefl _ hi
      simp only [level,if_true,Function.comp_apply]
      rw [abs_mul,abs_of_pos rp,Real.log_mul rp.ne' (abs_pos.mpr n0).ne']; ring

theorem Chain.rule (T : Chain g (fun i => columnPhase (f i) (r i)) k r l)
    (hr : Tendsto r atTop atTop) {F : ℝ} (hF : 0 ≤ F) (hf : ∀ᶠ i in atTop, ∀ j, (f i j:ℝ)/(r i:ℝ)^2 ≤ F)
    (fin : ∀ i, ∃ n, ∀ j, n < j → f i j = 0)
    {X : ℕ → ℝ} (hX : ∀ j, Tendsto (fun i => columnCouplingCoeff (f i) (r i) j) atTop (𝓝 (X j)))
    (o : Bool) {δ : ℝ} (hδ : o = true → δ ≠ 0)
    (h1 : Tendsto (fun i => (f i 1:ℝ)/(r i:ℝ)^2-1) atTop (𝓝 δ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ P : ℕ → ℝ, (∀ᶠ i in atTop, 0 < P i ∧
      TailRule (cube (size l)) (shuffles l) (tail (fun q => k q i) l) o (f i) (r i) T.A T.B C
        (T.e*oneSign o δ) (P i) (loopNodes (T.C i)) (loopJac (T.C i))) ∧
      Tendsto (fun i => (Real.log (P i) - ((added (tail (fun q => k q i) l) o).sum:ℝ)*Real.log (r i))/r i)
        atTop (𝓝 (total g l)) := by
  let J : ℕ → (Fin (size l) → ℝ) → ℂ := fun i y =>
    Complex.exp (couple (columnCouplingCoeff (f i) (r i)) (fun j => (loopNodes (T.C i) y j:ℂ)))
  have cb : ∀ᶠ i in atTop, ∀ j, ‖columnCouplingCoeff (f i) (r i) j‖ ≤ F := by
    filter_upwards [hf] with i hi j
    rw [columnCouplingCoeff_eq]
    split
    · rwa [norm_zero]
    · rw [Real.norm_of_nonneg (by positivity)]; exact hi j
  have bd : ∀ᶠ i in atTop, ∀ y, (∀ j, y j ∈ Set.Icc (0:ℝ) 1) → ∀ j,
      ‖(loopNodes (T.C i) y j:ℂ)‖ ≤ T.A ∧ ‖(loopNodes (T.C i) y j:ℂ)⁻¹‖ ≤ T.B := by
    filter_upwards [T.curve] with i hi y hy j
    have e : (loopNodes (T.C i) y j:ℂ) = T.C i j (y j) := (hi j).1.unit_eq (hy j)
    rw [e]; exact (hi j).2.2 _ (hy j)
  have rR : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have loc := T.loc.mul (F := J) (B := Real.exp (F*((size l:ℝ)^2/2*(1-T.A^2)⁻¹))) (by
      filter_upwards [T.curve] with i hi
      refine box_strong ?_
      obtain ⟨n,hn⟩ := fin i
      have co := box_continuous (C := T.C i) fun j => (hi j).1
      simp only [J,couple_finite hn,tracePower]
      refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
      refine continuousOn_finset_sum _ fun s _ => continuousOn_const.mul ?_
      refine (((continuousOn_finset_sum _ fun j _ => (co j).pow _).div_const _).pow 2).div_const _) (by
      filter_upwards [bd,hf] with i hi hj y hy
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (couple_bound hF hj T.A0.le T.A1 fun j => (hi y hy j).1))) (by
      intro σ s
      obtain ⟨π,hπ⟩ := T.mirror σ s
      obtain ⟨c,c0,hc⟩ := couple_positive X hπ
      refine ⟨c,c0,fun x => ?_⟩
      rw [← hc]
      refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
      refine couple_limit hX cb T.A0.le T.A1 (T.nodes σ x) ?_
      filter_upwards [bd,spot_mem (v := T.v) T.loc.sides rR σ x] with i hi m j
      exact (hi _ (fun j => Set.Ioc_subset_Icc_self (m j).1) j).1)
  obtain ⟨⟨V,V0,hV⟩,C₀,hC₀⟩ := loc.total rR T.unit
  obtain ⟨lv,lg⟩ := level_ends hr o hδ h1
  let s := oneSign o δ
  let d := fun i => (added (tail (fun q => k q i) l) o).sum
  let P := fun i => (r i:ℝ)^(d i)*|level o (f i) (r i)| * T.scale i*V
  refine ⟨max 1 (C₀/V),le_max_left _ _,P,?_,?_⟩
  · filter_upwards [T.curve,bd,T.pos,T.formula,loc.integrable,hC₀,lv,hr.eventually (eventually_gt_atTop 0),
      hV.eventually (Metric.closedBall_mem_nhds _ (by positivity : 0 < V/8))]
      with i hc hb hp hform hi hC hs r0 hball
    have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
    have l0 : 0 < |level o (f i) (r i)| := by
      refine abs_pos.mpr fun q => ?_
      rw [q,mul_zero] at hs; exact lt_irrefl _ hs
    have P0 : 0 < P i := by positivity
    let W := fun y => T.Φ i y * J i y
    let κ : ℂ := ((r i:ℝ):ℂ)^(d i)*(level o (f i) (r i):ℂ)*(T.scale i:ℂ)
    have nκ : ‖κ‖ = (r i:ℝ)^(d i)*|level o (f i) (r i)| * T.scale i := by
      simp only [κ,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg rp.le,Real.norm_eq_abs,
        abs_of_pos hp]
    have id (y) : loopJac (T.C i) y * ideal (shuffles l) (tail (fun q => k q i) l) o (f i) (r i)
        (loopNodes (T.C i) y) = κ * W y := by
      have q := hform y
      unfold ideal principal
      rw [Complex.exp_add]
      simp only [W,J,κ,d]
      linear_combination ((r i:ℝ):ℂ)^((added (tail (fun q => k q i) l) o).sum)*(level o (f i) (r i):ℂ)*
        Complex.exp (couple (columnCouplingCoeff (f i) (r i)) (fun j => (loopNodes (T.C i) y j:ℂ)))*q
    refine ⟨P0,⟨loop_rule (fun j => (hc j).1) (fun j => (hc j).2.1),cube_ae.mono fun y hy => hb y hy,
      ?_,?_,?_⟩⟩
    · simp only [id]; exact hi.const_mul κ
    · simp only [id,norm_mul,integral_const_mul,nκ]
      have k0 : 0 ≤ (r i:ℝ)^(d i)*|level o (f i) (r i)| * T.scale i := by positivity
      refine (mul_le_mul_of_nonneg_left hC k0).trans ?_
      calc _ = C₀/V*P i := by simp only [P]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) P0.le
    · simp only [id,integral_const_mul]
      have q : ((T.e*oneSign o δ*P i:ℝ):ℂ) = κ*((T.e*V:ℝ):ℂ) := by
        have : oneSign o δ*|level o (f i) (r i)| = level o (f i) (r i) := by
          rcases oneSign_unit o δ with u | u
          · rw [u] at hs ⊢; rw [one_mul] at hs ⊢; exact abs_of_pos hs
          · rw [u] at hs ⊢; rw [abs_of_neg (by linarith)]; ring
        rw [show T.e*oneSign o δ*P i = (r i:ℝ)^(d i)*(oneSign o δ*|level o (f i) (r i)|)*T.scale i*(T.e*V) by
          simp only [P]; ring,this]
        simp only [κ]; push_cast; ring
      rw [q,← mul_sub,norm_mul,nκ]
      have k0 : 0 ≤ (r i:ℝ)^(d i)*|level o (f i) (r i)| * T.scale i := by positivity
      rw [dist_eq_norm] at hball
      refine (mul_le_mul_of_nonneg_left hball k0).trans_eq ?_
      simp only [P]; ring
  · have a := (T.growth.add lg).add ((tendsto_const_nhds (x := Real.log V)).div_atTop rR)
    simp only [add_zero] at a
    refine a.congr' ?_
    filter_upwards [T.pos,lv,hr.eventually (eventually_gt_atTop 0)] with i hp hs r0
    have rp : (0:ℝ) < r i := Nat.cast_pos.mpr r0
    have l0 : 0 < |level o (f i) (r i)| := by
      refine abs_pos.mpr fun q => ?_
      rw [q,mul_zero] at hs; exact lt_irrefl _ hs
    simp only [P]
    rw [Real.log_mul (by positivity) V0.ne',Real.log_mul (by positivity) hp.ne',
      Real.log_mul (by positivity) l0.ne',Real.log_pow]
    simp only [d]; ring

end SignLaws.Master
