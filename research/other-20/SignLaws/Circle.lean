import SignLaws.Phase
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# How often the two signs occur along a line of phases

For a sign `σ` let `V σ b` be the length of the set of `s` in `(0,S]` at which the
product of the two sines has that sign. Both signs together fill the interval. After
averaging over `b`, the positive character values (negative products) get asymptotically
at least half.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped ENNReal
namespace SignLaws

/-- The product of the two sines. -/
def pair (A κ τ X b s : ℝ) : ℝ :=
  Real.sin (X + (b*A + b*κ + τ*s)) * Real.sin (X + (b*A + τ*s))

/-- `true` stands for negative character values, which come from positive products. -/
def Hits (neg : Bool) (A κ τ X b s : ℝ) : Prop :=
  if neg then 0 < pair A κ τ X b s else pair A κ τ X b s < 0

variable {A κ τ X S : ℝ}

theorem pair_continuous : Continuous (fun p : ℝ × ℝ => pair A κ τ X p.1 p.2) := by
  unfold pair; fun_prop

theorem hits_measurable (neg : Bool) :
    MeasurableSet {p : ℝ × ℝ | Hits neg A κ τ X p.1 p.2} := by
  cases neg
  · simp only [Hits,Bool.false_eq_true,if_false]
    exact (isOpen_lt pair_continuous continuous_const).measurableSet
  · simp only [Hits,if_true]
    exact (isOpen_lt continuous_const pair_continuous).measurableSet

theorem hits_measurable_at (neg : Bool) (b : ℝ) :
    MeasurableSet {s : ℝ | Hits neg A κ τ X b s} :=
  (measurable_const.prodMk measurable_id) (hits_measurable neg)

private theorem sine_zeros (hτ : τ ≠ 0) (u : ℝ) : {s : ℝ | Real.sin (u + τ*s) = 0}.Countable := by
  apply (countable_range (fun n : ℤ => ((n:ℝ)*Real.pi - u)/τ)).mono
  intro s hs
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
  exact ⟨n,by simp only [hn]; field_simp⟩

theorem pair_zero (hτ : τ ≠ 0) (b : ℝ) : volume {s : ℝ | pair A κ τ X b s = 0} = 0 := by
  apply Set.Countable.measure_zero
  apply ((sine_zeros hτ (X+(b*A+b*κ))).union (sine_zeros hτ (X+b*A))).mono
  intro s hs
  rcases mul_eq_zero.mp hs with h | h
  · left; rw [mem_setOf_eq,← h]; congr 1; ring
  · right; rw [mem_setOf_eq,← h]; congr 1; ring

/-- The length of the set of shifts with the given sign. -/
def V (neg : Bool) (A κ τ X S b : ℝ) : ℝ≥0∞ :=
  volume (Ioc 0 S ∩ {s | Hits neg A κ τ X b s})

theorem V_le (neg : Bool) (b : ℝ) : V neg A κ τ X S b ≤ ENNReal.ofReal S := by
  refine (measure_mono inter_subset_left).trans_eq ?_
  rw [Real.volume_Ioc,sub_zero]

theorem V_measurable (neg : Bool) : Measurable (V neg A κ τ X S) := by
  have : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc 0 S ∧ Hits neg A κ τ X p.1 p.2} :=
    (measurable_snd measurableSet_Ioc).inter (hits_measurable neg)
  exact measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) this

theorem V_total (hτ : τ ≠ 0) (b : ℝ) :
    ENNReal.ofReal S ≤ V true A κ τ X S b + V false A κ τ X S b := by
  have sub : Ioc 0 S ⊆ (Ioc 0 S ∩ {s | Hits true A κ τ X b s}) ∪
      (Ioc 0 S ∩ {s | Hits false A κ τ X b s}) ∪ {s | pair A κ τ X b s = 0} := by
    intro s hs
    rcases lt_trichotomy (pair A κ τ X b s) 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hs,by simpa [Hits] using h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨hs,by simpa [Hits] using h⟩)
  calc ENNReal.ofReal S = volume (Ioc 0 S) := by rw [Real.volume_Ioc,sub_zero]
    _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by rw [pair_zero hτ b,add_zero]; exact measure_union_le _ _

theorem V_zero (hτ : τ ≠ 0) : ENNReal.ofReal S ≤ V true A κ τ X S 0 := by
  refine (V_total (A := A) (κ := κ) (X := X) hτ 0).trans ?_
  have : V false A κ τ X S 0 = 0 := by
    have : Ioc 0 S ∩ {s | Hits false A κ τ X 0 s} = ∅ := by
      ext s
      simp only [Hits,pair,zero_mul,zero_add,Bool.false_eq_true,if_false,mem_inter_iff,
        mem_setOf_eq,mem_empty_iff_false,iff_false,not_and,not_lt]
      exact fun _ => mul_self_nonneg _
    rw [V,this,measure_empty]
  rw [this,add_zero]

/-- Moving `b` by a half turn of `b κ` exchanges the two signs, up to a shift of `s`. -/
theorem V_half (hκ : κ ≠ 0) (hτ : τ ≠ 0) (b : ℝ) :
    ENNReal.ofReal S ≤ V false A κ τ X S b + V false A κ τ X S (b + Real.pi/|κ|) +
      ENNReal.ofReal |Real.pi/|κ| * A/τ| := by
  let r := Real.pi/|κ|
  let δ := r * A/τ
  have flip (s : ℝ) : pair A κ τ X (b+r) s = - pair A κ τ X b (s+δ) := by
    have e2 : X + ((b+r)*A + τ*s) = X + (b*A + τ*(s+δ)) := by
      simp only [δ]; field_simp; ring
    have rk : r * κ = Real.pi ∨ r * κ = -Real.pi := by
      rcases abs_choice κ with h | h
      · left; simp only [r,h]; field_simp
      · right
        simp only [r,h]
        rw [div_mul_eq_mul_div,div_eq_iff (neg_ne_zero.mpr hκ)]
        ring
    unfold pair
    rw [e2]
    rcases rk with h | h
    · have e1 : X + ((b+r)*A + (b+r)*κ + τ*s) = X + (b*A + b*κ + τ*(s+δ)) + Real.pi := by
        rw [← h]; simp only [δ]; field_simp; ring
      rw [e1,Real.sin_add_pi]; ring
    · have e1 : X + ((b+r)*A + (b+r)*κ + τ*s) = X + (b*A + b*κ + τ*(s+δ)) - Real.pi := by
        have : Real.pi = -(r*κ) := by rw [h]; ring
        rw [this]; simp only [δ]; field_simp; ring
      rw [e1,Real.sin_sub_pi]; ring
  have key : V true A κ τ X S b ≤ V false A κ τ X S (b+r) + ENNReal.ofReal |δ| := by
    have e : V false A κ τ X S (b+r) =
        volume (Ioc δ (S+δ) ∩ {s | Hits true A κ τ X b s}) := by
      have : Ioc 0 S ∩ {s | Hits false A κ τ X (b+r) s} =
          (fun s => s + δ) ⁻¹' (Ioc δ (S+δ) ∩ {s | Hits true A κ τ X b s}) := by
        ext s
        simp only [Hits,mem_inter_iff,mem_setOf_eq,mem_preimage,mem_Ioc,flip,
          Bool.false_eq_true,if_false,if_true,neg_lt_zero]
        constructor
        · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨by linarith,by linarith⟩,h3⟩
        · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨by linarith,by linarith⟩,h3⟩
      rw [V,this,measure_preimage_add_right]
    rw [e]
    have sub : Ioc 0 S ∩ {s | Hits true A κ τ X b s} ⊆
        (Ioc δ (S+δ) ∩ {s | Hits true A κ τ X b s}) ∪ (Ioc 0 δ ∪ Ioc (S+δ) S) := by
      rintro s ⟨⟨h1,h2⟩,h3⟩
      by_cases a : s ≤ δ
      · exact Or.inr (Or.inl ⟨h1,a⟩)
      by_cases c : s ≤ S+δ
      · exact Or.inl ⟨⟨not_le.mp a,c⟩,h3⟩
      · exact Or.inr (Or.inr ⟨not_le.mp c,h2⟩)
    refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Ioc,Real.volume_Ioc]
    rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg h,ENNReal.ofReal_of_nonpos (by linarith : S - (S+δ) ≤ 0)]; simp
    · rw [abs_of_nonpos h,ENNReal.ofReal_of_nonpos (by linarith : δ - 0 ≤ 0)]
      simp
  calc _ ≤ V true A κ τ X S b + V false A κ τ X S b := V_total hτ b
    _ ≤ _ := add_le_add_right key _
    _ = _ := by ring

/-- The average over `b` in `(0,M]`. -/
theorem V_average (hκ : κ ≠ 0) (hτ : τ ≠ 0) (hS : 0 ≤ S) {M K : ℝ} (hM : 0 ≤ M)
    (h1 : Real.pi/|κ| ≤ K) (h2 : |Real.pi/|κ| * A/τ| ≤ K) :
    ENNReal.ofReal ((M*(S-K) - K*S)/2) ≤ ∫⁻ b in Ioc 0 M, V false A κ τ X S b := by
  let r := Real.pi/|κ|
  have r0 : 0 ≤ r := by positivity
  have K0 : 0 ≤ K := r0.trans h1
  let J := ∫⁻ b in Ioc 0 M, V false A κ τ X S b
  have mV : Measurable (V false A κ τ X S) := V_measurable false
  have cons (c : ℝ≥0∞) : ∫⁻ _ in Ioc (0:ℝ) M, c = c * ENNReal.ofReal M := by
    rw [setLIntegral_const,Real.volume_Ioc,sub_zero]
  have Jfin : J ≠ ∞ := by
    have : J ≤ ENNReal.ofReal S * ENNReal.ofReal M :=
      (lintegral_mono fun b => V_le false b).trans_eq (cons _)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) this
  have moved : ∫⁻ b in Ioc 0 M, V false A κ τ X S (b+r) ≤ J + ENNReal.ofReal (S*K) := by
    have e : ∫⁻ b in Ioc 0 M, V false A κ τ X S (b+r) = ∫⁻ b in Ioc r (M+r), V false A κ τ X S b := by
      rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc,
        ← lintegral_add_right_eq_self ((Ioc r (M+r)).indicator (V false A κ τ X S)) r]
      refine lintegral_congr fun b => ?_
      have : b ∈ Ioc 0 M ↔ b + r ∈ Ioc r (M+r) := by
        constructor <;> rintro ⟨a,c⟩ <;> exact ⟨by linarith,by linarith⟩
      by_cases h : b ∈ Ioc 0 M
      · rw [indicator_of_mem h,indicator_of_mem (this.mp h)]
      · rw [indicator_of_not_mem h,indicator_of_not_mem (fun c => h (this.mpr c))]
    rw [e]
    have sub : Ioc r (M+r) ⊆ Ioc 0 M ∪ Ioc M (M+r) := by
      rintro b ⟨a,c⟩
      by_cases h : b ≤ M
      · exact Or.inl ⟨by linarith,h⟩
      · exact Or.inr ⟨not_le.mp h,c⟩
    refine (lintegral_mono_set sub).trans ((lintegral_union_le _ _ _).trans (add_le_add_left ?_ _))
    refine (lintegral_mono fun b => V_le false b).trans ?_
    rw [setLIntegral_const,Real.volume_Ioc,add_sub_cancel_left,← ENNReal.ofReal_mul hS]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 hS)
  have total : ENNReal.ofReal (S*M) ≤ J + (J + ENNReal.ofReal (S*K)) + ENNReal.ofReal (K*M) := by
    rw [ENNReal.ofReal_mul hS,← cons,ENNReal.ofReal_mul K0,← cons]
    calc _ ≤ ∫⁻ b in Ioc 0 M, (V false A κ τ X S b + V false A κ τ X S (b+r) + ENNReal.ofReal K) :=
          lintegral_mono fun b => (V_half hκ hτ b).trans
            (add_le_add_left (ENNReal.ofReal_le_ofReal h2) _)
      _ = _ := by
          rw [lintegral_add_right _ measurable_const,lintegral_add_left mV]
      _ ≤ _ := by gcongr
  have Je : J = ENNReal.ofReal J.toReal := (ENNReal.ofReal_toReal Jfin).symm
  have J0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  change _ ≤ J
  rw [Je] at total ⊢
  rw [← ENNReal.ofReal_add J0 (by positivity),← ENNReal.ofReal_add J0 (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)]
    at total
  apply ENNReal.ofReal_le_ofReal
  linarith

end SignLaws
