import SignLaws.FixColumn
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Two even cycles

For two even parts the limit is given by the correlation of the two normal variables.
-/
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Real RealInnerProductSpace ENNReal
namespace SignLaws.Fix
open SignLaws.Long ProbabilityTheory

/-- The law of the vector is determined. -/
theorem joint_unique {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {G : ℕ → Ω → ℝ} {H : ℕ → Ω' → ℝ} {S : Finset ℕ}
    (J : Joint P G S) (J' : Joint P' H S) : P.map (ve G S) = P'.map (ve H S) := by
  haveI := isProbabilityMeasure_map (μ:=P) (ve_meas J.1).aemeasurable
  haveI := isProbabilityMeasure_map (μ:=P') (ve_meas J'.1).aemeasurable
  exact Measure.ext_of_charFun (funext fun t => tendsto_nhds_unique (ve_law J t) (ve_law J' t))

theorem prob_unique {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {G : ℕ → Ω → ℝ} {H : ℕ → Ω' → ℝ} {a b : ℕ} (hab : a ≠ b)
    (J : Joint P G {a,b}) (J' : Joint P' H {a,b}) :
    P {ω | G a ω*G b ω < 0} = P' {ω | H a ω*H b ω < 0} := by
  let U : Set (EuclideanSpace ℝ ({a,b} : Finset ℕ)) :=
    {x | x ⟨a,by simp⟩*x ⟨b,by simp⟩ < 0}
  have m : MeasurableSet U := (isOpen_lt ((continuous_apply (⟨a,by simp⟩ : ({a,b} : Finset ℕ))).mul
    (continuous_apply (⟨b,by simp⟩ : ({a,b} : Finset ℕ)))) continuous_const).measurableSet
  have e1 : P {ω | G a ω*G b ω < 0} = P.map (ve G {a,b}) U := by
    rw [Measure.map_apply (ve_meas J.1) m]; rfl
  have e2 : P' {ω | H a ω*H b ω < 0} = P'.map (ve H {a,b}) U := by
    rw [Measure.map_apply (ve_meas J'.1) m]; rfl
  rw [e1,e2,joint_unique J J']

/-- The standard normal law of the plane. -/
def pla : Measure (ℝ×ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure pla := by unfold pla; infer_instance

theorem pla_char (s t : ℝ) : ∫ z, Complex.exp ((s*z.1+t*z.2:ℝ)*Complex.I) ∂pla =
    Real.exp (-(s^2+t^2)/2) := by
  have g (s : ℝ) : ∫ x : ℝ, Complex.exp ((s*x:ℝ)*Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp ((-(s^2)/2:ℝ)) := by
    have := charFun_gaussianReal (μ:=0) (v:=1) s
    rw [charFun_apply_real] at this
    refine Eq.trans ?_ (this.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce; congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have e : ∀ z : ℝ×ℝ, Complex.exp ((s*z.1+t*z.2:ℝ)*Complex.I) =
      Complex.exp ((s*z.1:ℝ)*Complex.I)*Complex.exp ((t*z.2:ℝ)*Complex.I) := fun z => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  unfold pla
  rw [integral_prod_mul (fun x : ℝ => Complex.exp ((s*x:ℝ)*Complex.I)) (fun x : ℝ => Complex.exp ((t*x:ℝ)*Complex.I)),
    g,g,← Complex.exp_add,Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- The density of the plane. -/
theorem pla_density : pla = (volume : Measure (ℝ×ℝ)).withDensity
    fun z => ENNReal.ofReal ((2*π)⁻¹*Real.exp (-(z.1^2+z.2^2)/2)) := by
  unfold pla
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  congr 1
  funext z
  unfold gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have p := Real.pi_pos
  have s : √(2*π)*√(2*π) = 2*π := Real.mul_self_sqrt (by positivity)
  simp only [NNReal.coe_one,mul_one,sub_zero]
  have s' : (2*π)⁻¹ = (√(2*π))⁻¹*(√(2*π))⁻¹ := by rw [← mul_inv,s]
  rw [s']
  have : Real.exp (-(z.1^2+z.2^2)/2) = Real.exp (-z.1^2/2)*Real.exp (-z.2^2/2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- The angles of the sector. -/
def ang (β : ℝ) : Set ℝ := {x | Real.cos x*Real.cos (x-β) < 0}

theorem ang_vol {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ π) :
    volume (Set.Ioo (-π) π ∩ ang β) = ENNReal.ofReal (2*β) := by
  have p := Real.pi_pos
  have e : Set.Ioo (-π) π ∩ ang β = Set.Ioo (-(π/2)) (β-π/2) ∪
      (Set.Ioo (π/2) (min π (π/2+β)) ∪ Set.Ioo (-π) (β-3*π/2)) := by
    ext x
    simp only [ang,Set.mem_inter_iff,Set.mem_Ioo,Set.mem_setOf_eq,Set.mem_union,lt_min_iff]
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      rcases lt_trichotomy x (-(π/2)) with c|c|c
      · have c1 : Real.cos x < 0 := by
          rw [← Real.cos_neg]; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
        have c2 : 0 < Real.cos (x-β) := pos_of_mul_neg_right h c1.le
        refine Or.inr (Or.inr ⟨a,?_⟩)
        by_contra n
        have : Real.cos (x-β) ≤ 0 := by
          rw [← Real.cos_neg]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        linarith
      · subst c; simp at h
      · rcases lt_trichotomy x (π/2) with d|d|d
        · have c1 : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨c,d⟩
          have c2 : Real.cos (x-β) < 0 := neg_of_mul_neg_right h c1.le
          refine Or.inl ⟨c,?_⟩
          by_contra n
          have : 0 ≤ Real.cos (x-β) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
          linarith
        · subst d; simp at h
        · have c1 : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt d (by linarith)
          have c2 : 0 < Real.cos (x-β) := pos_of_mul_neg_right h c1.le
          refine Or.inr (Or.inl ⟨d,b,?_⟩)
          by_contra n
          have : Real.cos (x-β) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
          linarith
    · rintro (⟨a,b⟩|⟨a,b,c⟩|⟨a,b⟩)
      · refine ⟨⟨by linarith,by linarith⟩,mul_neg_of_pos_of_neg (Real.cos_pos_of_mem_Ioo ⟨a,by linarith⟩) ?_⟩
        rw [← Real.cos_neg]; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      · exact ⟨⟨by linarith,b⟩,mul_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt a (by linarith))
          (Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)⟩
      · refine ⟨⟨a,by linarith⟩,mul_neg_of_neg_of_pos ?_ ?_⟩
        · rw [← Real.cos_neg]; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
        · rw [← Real.cos_add_two_pi]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have d1 : Disjoint (Set.Ioo (-(π/2)) (β-π/2)) (Set.Ioo (π/2) (min π (π/2+β)) ∪ Set.Ioo (-π) (β-3*π/2)) := by
    refine Set.disjoint_left.mpr fun x hx h => ?_
    rcases h with h|h <;> linarith [hx.1,hx.2,h.1,h.2]
  have d2 : Disjoint (Set.Ioo (π/2) (min π (π/2+β))) (Set.Ioo (-π) (β-3*π/2)) :=
    Set.disjoint_left.mpr fun x hx h => by linarith [hx.1,h.2]
  rw [e,measure_union d1 (measurableSet_Ioo.union measurableSet_Ioo),measure_union d2 measurableSet_Ioo,
    Real.volume_Ioo,Real.volume_Ioo,Real.volume_Ioo]
  rcases le_total β (π/2) with h|h
  · rw [min_eq_right (by linarith),ENNReal.ofReal_of_nonpos (show β-3*π/2 - -π ≤ 0 by linarith),add_zero,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  · rw [min_eq_left (by linarith),← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

/-- The mass of a cone is proportional to its angle. -/
theorem cone {A : Set (ℝ×ℝ)} {T : Set ℝ} (hA : MeasurableSet A) (hT : MeasurableSet T)
    (h : ∀ r x : ℝ, 0 < r → ((r*Real.cos x,r*Real.sin x) ∈ A ↔ x ∈ T)) :
    pla A = (∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (r*((2*π)⁻¹*Real.exp (-r^2/2))))*
      volume (Set.Ioo (-π) π ∩ T) := by
  rw [pla_density,withDensity_apply _ hA,← lintegral_indicator hA,← lintegral_comp_polarCoord_symm]
  have e : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • A.indicator (fun z : ℝ×ℝ =>
      ENNReal.ofReal ((2*π)⁻¹*Real.exp (-(z.1^2+z.2^2)/2))) (polarCoord.symm p) =
      ENNReal.ofReal (p.1*((2*π)⁻¹*Real.exp (-p.1^2/2)))*T.indicator 1 p.2 := fun p hp => by
    have r0 : 0 < p.1 := hp.1
    have s : polarCoord.symm p = (p.1*Real.cos p.2,p.1*Real.sin p.2) := rfl
    have q : (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2 = p.1^2 := by
      have := Real.sin_sq_add_cos_sq p.2
      linear_combination p.1^2*this
    rw [s]
    by_cases c : p.2 ∈ T
    · rw [Set.indicator_of_mem c,Set.indicator_of_mem ((h _ _ r0).mpr c)]
      simp only [Pi.one_apply,mul_one,smul_eq_mul]
      rw [q,ENNReal.ofReal_mul r0.le]
    · rw [Set.indicator_of_not_mem c,Set.indicator_of_not_mem fun k => c ((h _ _ r0).mp k),smul_zero,mul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet (Eventually.of_forall e)]
  have t : polarCoord.target = Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-π) π := rfl
  rw [t,Measure.volume_eq_prod,← Measure.prod_restrict,
    lintegral_prod_mul (f:=fun r : ℝ => ENNReal.ofReal (r*((2*π)⁻¹*Real.exp (-r^2/2)))) (g:=T.indicator 1)
      (Measurable.aemeasurable (by fun_prop)) (measurable_one.indicator hT).aemeasurable]
  congr 1
  rw [lintegral_indicator_one hT,Measure.restrict_apply hT,Set.inter_comm]

/-- The mass of the sector with a negative product. -/
theorem sector {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ π) :
    pla {z | z.1*(Real.cos β*z.1+Real.sin β*z.2) < 0} = ENNReal.ofReal (β/π) := by
  have p := Real.pi_pos
  have mA : MeasurableSet {z : ℝ×ℝ | z.1*(Real.cos β*z.1+Real.sin β*z.2) < 0} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have mT : MeasurableSet (ang β) := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have a := cone mA mT fun r x hr => by
    simp only [Set.mem_setOf_eq,ang]
    have : r*Real.cos x*(Real.cos β*(r*Real.cos x)+Real.sin β*(r*Real.sin x)) =
        r^2*(Real.cos x*Real.cos (x-β)) := by rw [Real.cos_sub]; ring
    rw [this]
    constructor
    · intro h; exact neg_of_mul_neg_right h (by positivity)
    · intro h; exact mul_neg_of_pos_of_neg (by positivity) h
  have b := cone MeasurableSet.univ MeasurableSet.univ fun r x _ => by simp
  rw [measure_univ,Set.inter_univ,Real.volume_Ioo] at b
  rw [a,ang_vol h0 h1]
  set c := ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal (r*((2*π)⁻¹*Real.exp (-r^2/2)))
  have e : ENNReal.ofReal (2*β) = ENNReal.ofReal (π - -π)*ENNReal.ofReal (β/π) := by
    rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; field_simp; ring
  rw [e,← mul_assoc,← b,one_mul]

/-- The correlation of two of the variables. -/
def cor (a b : ℕ) : ℝ := cov a b/√(cov a a*cov b b)

/-- The model in the plane. -/
theorem model {a b : ℕ} (hab : a ≠ b) (ha : Even a) (hb : Even b) (a0 : a ≠ 0) (b0 : b ≠ 0) :
    -1 ≤ cor a b ∧ cor a b ≤ 1 ∧ Joint pla (fun k z => if k = a then √(cov a a)*z.1 else
      √(cov b b)*(Real.cos (Real.arccos (cor a b))*z.1+Real.sin (Real.arccos (cor a b))*z.2)) {a,b} := by
  have pa := cov_pos ha a0
  have pb := cov_pos hb b0
  have sym : cov b a = cov a b := by unfold cov; rw [mul_comm (Qp b)]; ring
  have sa := Real.sq_sqrt pa.le
  have sb := Real.sq_sqrt pb.le
  have ra := Real.sqrt_pos.mpr pa
  have rb := Real.sqrt_pos.mpr pb
  have cs : cov a b^2 ≤ cov a a*cov b b := by
    have h := Va_nonneg (lc {a,b} fun k => if k = a then cov a b else -(cov a a))
    rw [Va_lc,sum_pair hab,sum_pair hab,sum_pair hab] at h
    simp only [if_pos,if_neg hab.symm,sym] at h
    have : 0 ≤ cov a a*(cov a a*cov b b-cov a b^2) := by linarith
    linarith [(mul_nonneg_iff_of_pos_left pa).mp this]
  have c0 : cov a b = √(cov a a)*√(cov b b)*cor a b := by
    unfold cor; rw [Real.sqrt_mul pa.le]; field_simp
  have c1 : cor a b^2 ≤ 1 := by
    rw [c0,mul_pow,mul_pow,sa,sb] at cs
    exact (mul_le_iff_le_one_right (mul_pos pa pb)).mp cs
  have ab := abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; exact c1 : cor a b*cor a b ≤ 1)
  obtain ⟨l,u⟩ := abs_le.mp ab
  refine ⟨l,u,fun k _ => ?_,fun t => ?_⟩
  · beta_reduce; split_ifs <;> fun_prop
  · set β := Real.arccos (cor a b)
    have cb : Real.cos β = cor a b := Real.cos_arccos l u
    have one := Real.sin_sq_add_cos_sq β
    have e (z : ℝ×ℝ) : ∑ k ∈ ({a,b} : Finset ℕ), t k*(if k = a then √(cov a a)*z.1 else
        √(cov b b)*(Real.cos β*z.1+Real.sin β*z.2)) =
        (t a*√(cov a a)+t b*√(cov b b)*Real.cos β)*z.1+(t b*√(cov b b)*Real.sin β)*z.2 := by
      rw [sum_pair hab,if_pos rfl,if_neg hab.symm]; ring
    simp_rw [e]
    rw [pla_char,sum_pair hab,sum_pair hab,sum_pair hab,sym]
    congr 3
    congr 1
    rw [c0,← cb]
    linear_combination (t b)^2*√(cov b b)^2*one + (t a)^2*sa+(t b)^2*sb

/-- **Two even parts**: the probability of a negative product. -/
theorem two_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ}
    {a b : ℕ} (hab : a ≠ b) (ha : Even a) (hb : Even b) (a0 : a ≠ 0) (b0 : b ≠ 0) (J : Joint P G {a,b}) :
    (P {ω | G a ω*G b ω < 0}).toReal = 1/2-Real.arcsin (cor a b)/π := by
  obtain ⟨l,u,M⟩ := model hab ha hb a0 b0
  have p := Real.pi_pos
  rw [prob_unique hab J M]
  have ra := Real.sqrt_pos.mpr (cov_pos ha a0)
  have rb := Real.sqrt_pos.mpr (cov_pos hb b0)
  have e : {z : ℝ×ℝ | (if a = a then √(cov a a)*z.1 else
      √(cov b b)*(Real.cos (Real.arccos (cor a b))*z.1+Real.sin (Real.arccos (cor a b))*z.2))*
      (if b = a then √(cov a a)*z.1 else
      √(cov b b)*(Real.cos (Real.arccos (cor a b))*z.1+Real.sin (Real.arccos (cor a b))*z.2)) < 0} =
      {z | z.1*(Real.cos (Real.arccos (cor a b))*z.1+Real.sin (Real.arccos (cor a b))*z.2) < 0} := by
    ext z
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,if_pos rfl,if_neg hab.symm]
    have : ∀ x y : ℝ, √(cov a a)*x*(√(cov b b)*y) = (√(cov a a)*√(cov b b))*(x*y) := fun x y => by ring
    rw [this]
    exact ⟨fun h => neg_of_mul_neg_right h (by positivity),fun h => mul_neg_of_pos_of_neg (by positivity) h⟩
  beta_reduce
  rw [e,sector (Real.arccos_nonneg _) (Real.arccos_le_pi _),
    ENNReal.toReal_ofReal (div_nonneg (Real.arccos_nonneg _) p.le),Real.arccos]
  field_simp

end SignLaws.Fix

/-- **Theorem 1.3, two even parts.** If exactly two parts `a ≠ b` of `ρ` are even, the share of the
negative values tends to `1/2 - arcsin κ/π`, where `κ` is the correlation of the two normal
variables. -/
theorem SignLaws.two_even_columns (ρ : List ℕ) (h2 : ∀ k ∈ ρ, 2 ≤ k) {a b : ℕ} (hab : a ≠ b)
    (h : (ρ.filter fun k => decide (Even k)).Perm [a,b]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ g : Equiv.Perm (Fin n), g.cycleType = ρ →
    |(Nat.card {χ // χ ∈ Irr (Equiv.Perm (Fin n)) ∧ (χ g).re < 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Equiv.Perm (Fin n))} -
        (1/2 - Real.arcsin (SignLaws.Fix.cor a b)/Real.pi)| < ε ∧
    (Nat.card {χ // χ ∈ Irr (Equiv.Perm (Fin n)) ∧ χ g = 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Equiv.Perm (Fin n))} < ε := by
  have mem (k : ℕ) : k ∈ ρ ∧ Even k ↔ k = a ∨ k = b := by
    have := h.mem_iff (a:=k)
    simpa [List.mem_filter] using this
  have ha := (mem a).mpr (Or.inl rfl)
  have hb := (mem b).mpr (Or.inr rfl)
  have a2 := h2 a ha.1
  have b2 := h2 b hb.1
  have S : ρ.toFinset.filter Even = {a,b} := by
    ext k
    rw [Finset.mem_filter,List.mem_toFinset,mem]; simp
  obtain ⟨P,G,hP,J⟩ := SignLaws.Fix.joint_exists ({a,b} : Finset ℕ)
  have t := SignLaws.Fix.two_even hab ha.2 hb.2 (by omega) (by omega) J
  have J' : SignLaws.Fix.Joint P G (ρ.toFinset.filter Even) := by rw [S]; exact J
  filter_upwards [SignLaws.short_columns ρ h2 J' hε] with n k g hg
  have k := (k g hg).2
  have e : {ω | ((ρ.filter fun k => decide (Even k)).map fun k => G k ω).prod < 0} =
      {ω | G a ω*G b ω < 0} := by
    ext ω
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,(h.map fun k => G k ω).prod_eq]; simp
  rw [e,t] at k
  exact k
