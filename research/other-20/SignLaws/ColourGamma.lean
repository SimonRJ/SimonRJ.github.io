import SignLaws.ColourCentral
import Hopkins.Resample

/-!
# Sums of independent exponential variables

The sum of the first `c` coordinates of a block of the model has the distribution function
`1 - exp (-t) * ∑ k < c, t ^ k / k!`. At `t = c` its value is at least one half.
-/
noncomputable section
open Real Finset MeasureTheory Set
namespace SignLaws.Colours
open Hopkins

/-- The first terms of the exponential series. -/
def poly (c : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range c, t^k/(k.factorial:ℝ)

theorem poly_continuous (c : ℕ) : Continuous (poly c) := by
  unfold poly; fun_prop

theorem poly_nonneg (c : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ poly c t :=
  sum_nonneg fun k _ => by positivity

theorem poly_succ (c : ℕ) (t : ℝ) :
    poly (c+1) t = 1 + ∑ k ∈ Finset.range c, t^(k+1)/((k+1).factorial:ℝ) := by
  unfold poly
  rw [Finset.sum_range_succ']
  simp [add_comm]

theorem poly_deriv (c : ℕ) (t : ℝ) : HasDerivAt (poly (c+1)) (poly c t) t := by
  have e : poly (c+1) = fun t => 1 + ∑ k ∈ Finset.range c, t^(k+1)/((k+1).factorial:ℝ) :=
    funext (poly_succ c)
  rw [e]
  unfold poly
  refine HasDerivAt.const_add 1 (HasDerivAt.sum fun k _ => ?_)
  have h := (hasDerivAt_pow (k+1) t).div_const ((k+1).factorial:ℝ)
  convert h using 1
  have : (k.factorial:ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp; ring

/-- The distribution function of a sum of `c` exponential variables. -/
def dist (c : ℕ) (t : ℝ) : ℝ := if 0 ≤ t then 1 - exp (-t)*poly c t else 0

theorem dist_step (c : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Ioc (0:ℝ) 1, dist c (t - expQuantile u) = dist (c+1) t := by
  have e0 := exp_pos (-t)
  have e1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have split : Ioc (0:ℝ) 1 = Ioo 0 (exp (-t)) ∪ Icc (exp (-t)) 1 := by
    ext u; simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioo,Set.mem_Icc]
    constructor
    · rintro ⟨a,b⟩
      rcases lt_or_le u (exp (-t)) with h | h
      · exact Or.inl ⟨a,h⟩
      · exact Or.inr ⟨h,b⟩
    · rintro (⟨a,b⟩ | ⟨a,b⟩)
      · exact ⟨a,b.le.trans e1⟩
      · exact ⟨e0.trans_le a,b⟩
  have low : ∀ u ∈ Ioo (0:ℝ) (exp (-t)), dist c (t-expQuantile u) = 0 := by
    intro u hu
    have q : expQuantile u = -log u := if_pos ⟨hu.1,hu.2.le.trans e1⟩
    have : log u < -t := (log_lt_iff_lt_exp hu.1).mpr hu.2
    unfold dist
    rw [q,if_neg (by linarith)]
  have high : ∀ u ∈ Icc (exp (-t)) 1, dist c (t-expQuantile u) =
      1 - exp (-t)*(poly c (t+log u)*u⁻¹) := by
    intro u hu
    have u0 := e0.trans_le hu.1
    have q : expQuantile u = -log u := if_pos ⟨u0,hu.2⟩
    have : -t ≤ log u := (le_log_iff_exp_le u0).mpr hu.1
    unfold dist
    rw [q,if_pos (by linarith),show -(t- -log u) = -t+ -log u by ring,Real.exp_add,
      Real.exp_neg (log u),exp_log u0,sub_neg_eq_add]
    ring
  have cont : ContinuousOn (fun u => 1 - exp (-t)*(poly c (t+log u)*u⁻¹)) (Icc (exp (-t)) 1) := by
    intro u hu
    have u0 := (e0.trans_le hu.1).ne'
    have a : ContinuousAt (fun u => poly c (t+log u)) u :=
      (poly_continuous c).continuousAt.comp (continuousAt_const.add (continuousAt_log u0))
    exact (continuousAt_const.sub (continuousAt_const.mul (a.mul (continuousAt_inv₀ u0)))).continuousWithinAt
  have int : IntegrableOn (fun u => dist c (t-expQuantile u)) (Icc (exp (-t)) 1) :=
    (cont.integrableOn_Icc).congr_fun (fun u hu => (high u hu).symm) measurableSet_Icc
  have int0 : IntegrableOn (fun u => dist c (t-expQuantile u)) (Ioo 0 (exp (-t))) :=
    integrableOn_zero.congr_fun (fun u hu => (low u hu).symm) measurableSet_Ioo
  rw [split,setIntegral_union (by
      rw [Set.disjoint_left]; intro u a b; exact absurd a.2 (not_lt.mpr b.1))
    measurableSet_Icc int0 int,setIntegral_congr_fun measurableSet_Ioo low,
    setIntegral_congr_fun measurableSet_Icc high,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le e1]
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun u => u - exp (-t)*poly (c+1) (t+log u))
    (f':=fun u => 1 - exp (-t)*(poly c (t+log u)*u⁻¹)) (a:=exp (-t)) (b:=1)
    (fun u hu => by
      rw [uIcc_of_le e1] at hu
      have u0 := (e0.trans_le hu.1).ne'
      have l := (hasDerivAt_log u0).const_add t
      exact (hasDerivAt_id u).sub (((poly_deriv c _).comp u l).const_mul _))
    (by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le e1])
  rw [ftc]
  simp only [log_exp,log_one,add_zero,add_neg_cancel,integral_zero,zero_add]
  have z : poly (c+1) 0 = 1 := by rw [poly_succ]; simp
  rw [z,dist,if_pos ht]
  ring

theorem dist_zero (t : ℝ) : dist 0 t = if 0 ≤ t then 1 else 0 := by
  unfold dist poly; simp

theorem dist_neg (c : ℕ) {t : ℝ} (ht : t < 0) : dist c t = 0 := if_neg (not_le.mpr ht)

/-! ## The law in the model -/

theorem sum_law (m c : ℕ) (t : ℝ) :
    model.real {ω | ∑ i ∈ Finset.range c, baseX ω (m+i) ≤ t} = dist c t := by
  induction c generalizing t with
  | zero =>
    rw [dist_zero]
    by_cases h : 0 ≤ t <;> simp [h]
  | succ c ih =>
    rcases lt_or_le t 0 with h | h
    · rw [dist_neg _ h]
      have : {ω : ℕ → ℝ | ∑ i ∈ Finset.range (c+1), baseX ω (m+i) ≤ t} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_le]
        exact h.trans_le (sum_nonneg fun _ _ => expQuantile_nonneg _)
      rw [this]; simp
    have meas : MeasurableSet {ω : ℕ → ℝ | ∑ i ∈ Finset.range (c+1), baseX ω (m+i) ≤ t} :=
      measurableSet_le (Finset.measurable_sum _ fun _ _ => measurable_baseX _) measurable_const
    rw [Measure.real,← resample_map (m+c),Measure.map_apply (measurable_resample _) meas,
      Measure.prod_apply_symm ((measurable_resample _) meas),← integral_toReal
        (measurable_measure_prodMk_right ((measurable_resample _) meas)).aemeasurable
        (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
    rw [← dist_step c h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    beta_reduce
    rw [← ih]
    unfold Measure.real
    congr 2
    ext ω
    simp only [Set.mem_preimage,Set.mem_setOf_eq,Finset.sum_range_succ,resample]
    have e : ∑ i ∈ Finset.range c, baseX (Function.update ω (m+c) u) (m+i) =
        ∑ i ∈ Finset.range c, baseX ω (m+i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [baseX,baseX,Function.update_of_ne (by omega)]
    rw [e,baseX,Function.update_self,le_sub_iff_add_le]

/-! ## The median -/

theorem pair_terms (c : ℕ) (hc : 0 < c) (j : ℕ) (hj : j < c) :
    (c:ℝ)^(c-1-j)/((c-1-j).factorial:ℝ) ≤ (c:ℝ)^(c+j)/((c+j).factorial:ℝ) := by
  have cr : (0:ℝ) < c := by exact_mod_cast hc
  have step (k : ℕ) : (c:ℝ)^(k+1)/((k+1).factorial:ℝ) = (c:ℝ)^k/(k.factorial:ℝ)*(c/(k+1)) := by
    have : (k.factorial:ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  induction j with
  | zero =>
    have := step (c-1)
    rw [Nat.sub_add_cancel hc,Nat.cast_sub hc,Nat.cast_one,sub_add_cancel,div_self cr.ne',mul_one] at this
    simpa using this.ge
  | succ j ih =>
    have h := ih (by omega)
    have a := step (c-1-(j+1))
    rw [show c-1-(j+1)+1 = c-1-j by omega] at a
    have b := step (c+j)
    rw [show c+(j+1) = c+j+1 by omega,b]
    rw [a] at h
    set A := (c:ℝ)^(c-1-(j+1))/((c-1-(j+1)).factorial:ℝ)
    set D := (c:ℝ)^(c+j)/((c+j).factorial:ℝ)
    have A0 : 0 ≤ A := by positivity
    have e : ((c-1-(j+1):ℕ):ℝ)+1 = c-1-j := by
      have : c-1-(j+1)+1+1+j = c := by omega
      have : ((c-1-(j+1):ℕ):ℝ)+1+1+j = c := by exact_mod_cast this
      linarith
    rw [e] at h
    have p : (0:ℝ) < c-1-j := by rw [← e]; positivity
    have q : (0:ℝ) < (c+j:ℕ)+1 := by positivity
    have k := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (c:ℝ)/((c+j:ℕ)+1))
    refine le_trans ?_ k
    rw [mul_assoc]
    refine le_mul_of_one_le_right A0 ?_
    rw [div_mul_div_comm,one_le_div (by positivity)]
    push_cast
    nlinarith only [sq_nonneg ((j:ℝ)+1)]

theorem poly_half (c : ℕ) (hc : 0 < c) : 2*poly c c ≤ exp c := by
  have cr : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have b := Real.sum_le_exp_of_nonneg cr (c+c)
  rw [Finset.sum_range_add] at b
  have r := Finset.sum_range_reflect (fun k => (c:ℝ)^k/(k.factorial:ℝ)) c
  have m : ∑ j ∈ Finset.range c, (c:ℝ)^(c-1-j)/((c-1-j).factorial:ℝ) ≤
      ∑ j ∈ Finset.range c, (c:ℝ)^(c+j)/((c+j).factorial:ℝ) :=
    sum_le_sum fun j hj => pair_terms c hc j (Finset.mem_range.mp hj)
  have m' : poly c c ≤ ∑ j ∈ Finset.range c, (c:ℝ)^(c+j)/((c+j).factorial:ℝ) := by
    unfold poly; exact r.symm.le.trans m
  unfold poly at m' ⊢
  linarith only [b,m']

theorem dist_half (c : ℕ) (hc : 0 < c) : 1/2 ≤ dist c c := by
  rw [dist,if_pos (Nat.cast_nonneg _)]
  have h := mul_le_mul_of_nonneg_left (poly_half c hc) (exp_pos (-(c:ℝ))).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

section Palette
variable [Palette]

/-- Every share below one half is reached by the rows of blocks. -/
theorem gamma_exists {a : ℝ} (h0 : 0 < a) (h1 : a < 1/2) : ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
    ∀ δ > 0, a - δ < model.real {ω | exponentialX ω 1 < γ} ∧
      1 - a - δ < model.real {ω | γ < exponentialX ω 1} := by
  have pr := pal_real
  let F (x : ℝ) := 1 - exp (-(pal*x))*poly pal (pal*x)
  have cF : Continuous F := by
    unfold F
    exact continuous_const.sub ((by fun_prop : Continuous fun x : ℝ => exp (-((pal:ℝ)*x))).mul
      ((poly_continuous pal).comp (by fun_prop)))
  have law (x : ℝ) (hx : 0 ≤ x) : model.real {ω | exponentialX ω 1 ≤ x} = F x := by
    have := sum_law (pal*1) pal (pal*x)
    rw [dist,if_pos (by positivity)] at this
    rw [← show _ = F x from this]
    congr 1; ext ω
    simp only [Set.mem_setOf_eq,exponentialX]
    rw [div_le_iff₀ pr,mul_comm x]
  have F0 : F 0 = 0 := by
    have : poly pal 0 = 1 := by
      obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero (show pal ≠ 0 from pal_pos.ne')
      rw [hc,Nat.succ_eq_add_one,poly_succ]; simp
    simp [F,this]
  have F1 : 1/2 ≤ F 1 := by
    have := dist_half pal pal_pos
    rw [dist,if_pos (Nat.cast_nonneg _)] at this
    simpa [F] using this
  obtain ⟨γ,⟨g0,g1⟩,hγ⟩ := intermediate_value_Icc (zero_le_one' ℝ) cF.continuousOn
    (show a ∈ Icc (F 0) (F 1) from ⟨by rw [F0]; exact h0.le,h1.le.trans F1⟩)
  have p0 : 0 < γ := lt_of_le_of_ne g0 (by rintro rfl; rw [F0] at hγ; exact h0.ne hγ)
  have p1 : γ < 1 := lt_of_le_of_ne g1 (by rintro rfl; rw [hγ] at F1; exact absurd h1 (not_lt.mpr F1))
  refine ⟨γ,p0,p1,fun δ hδ => ⟨?_,?_⟩⟩
  · have near := cF.continuousAt.eventually (lt_mem_nhds (show a-δ < F γ by linarith))
    obtain ⟨x,⟨hx,h⟩⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT p0)).exists
    rw [← law x h.1.le] at hx
    exact hx.trans_le (measureReal_mono fun ω (hω : _ ≤ x) => hω.trans_lt h.2)
  · have e : {ω | γ < exponentialX ω 1} = {ω | exponentialX ω 1 ≤ γ}ᶜ := by ext ω; simp
    rw [e,measureReal_compl (measurableSet_le (measurable_exponentialX 1) measurable_const),
      law γ g0,hγ,measureReal_univ_eq_one]
    linarith

end Palette
end SignLaws.Colours
