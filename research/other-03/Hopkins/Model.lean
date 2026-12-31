import Hopkins.ModelTail
import Hopkins.Palette
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure

/-!
# A probability space for the limiting multiplicities

Use independent uniform coordinates on (0,1]. The negative logarithm
transforms them into independent mean-one exponentials. Extending the
transformation by zero gives nonnegative values at every sample point.
-/

noncomputable section
namespace Hopkins
open MeasureTheory Real Set

/-- Exponential transform, extended by zero off the unit interval. -/
def expQuantile (x : ℝ) : ℝ := if 0 < x ∧ x ≤ 1 then -log x else 0

theorem expQuantile_nonneg (x : ℝ) : 0 ≤ expQuantile x := by
  unfold expQuantile
  split
  · next h => exact neg_nonneg.mpr (Real.log_nonpos h.1.le h.2)
  · exact le_rfl

private theorem expQuantile_tail_pos {a : ℝ} (ha : 0 < a) :
    expQuantile ⁻¹' Ici a = Ioc 0 (exp (-a)) := by
  ext x
  change a ≤ expQuantile x ↔ 0 < x ∧ x ≤ exp (-a)
  constructor
  · intro hx
    unfold expQuantile at hx
    split at hx
    · next h => exact ⟨h.1, (Real.log_le_iff_le_exp h.1).mp (le_neg.mp hx)⟩
    · exact False.elim (not_le.mpr ha hx)
  · rintro ⟨hx, he⟩
    have hx' := he.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))
    rw [expQuantile, if_pos ⟨hx, hx'⟩, le_neg]
    exact (Real.log_le_iff_le_exp hx).mpr he

theorem measurable_expQuantile : Measurable expQuantile := by
  apply measurable_of_Ici
  intro a
  rcases le_or_gt a 0 with ha | ha
  · have hu : expQuantile ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun x => ha.trans (expQuantile_nonneg x)
    rw [hu]
    exact MeasurableSet.univ
  · rw [expQuantile_tail_pos ha]
    exact measurableSet_Ioc

/-- Independent mean-one exponential coordinates for the model below. -/
def baseX (ω : ℕ → ℝ) (k : ℕ) := expQuantile (ω k)

theorem measurable_baseX (k : ℕ) : Measurable (fun ω => baseX ω k) :=
  measurable_expQuantile.comp (measurable_pi_apply k)

/-- The mean of the exponential coordinates of all colours at one part size. -/
def exponentialX [Palette] (ω : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range pal, baseX ω (pal*k+i))/pal

theorem measurable_exponentialX [Palette] (k : ℕ) : Measurable (fun ω => exponentialX ω k) :=
  (Finset.measurable_sum _ fun _ _ => measurable_baseX _).div_const _

theorem exponentialX_nonneg [Palette] (ω : ℕ → ℝ) (k : ℕ) : 0 ≤ exponentialX ω k :=
  div_nonneg (Finset.sum_nonneg fun _ _ => expQuantile_nonneg _) pal_real.le

theorem exponentialX_one : @exponentialX Palette.one = baseX := by
  funext ω k
  simp [exponentialX,pal,Palette.one]

/-- Uniform probability measure on (0,1]. -/
def uniform01 : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform01 := by
  constructor
  rw [uniform01, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

theorem uniform01_tail {a : ℝ} (ha : 0 ≤ a) :
    uniform01.real (expQuantile ⁻¹' Ici a) = exp (-a) := by
  rcases ha.eq_or_lt with rfl | ha
  · have hu : expQuantile ⁻¹' Ici 0 = univ := eq_univ_of_forall expQuantile_nonneg
    simp [hu]
  · have hs : Ioc 0 (exp (-a)) ⊆ Ioc 0 1 :=
      Ioc_subset_Ioc le_rfl (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))
    rw [expQuantile_tail_pos ha, Measure.real, uniform01, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hs, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Countable product of uniform measures on (0,1]. -/
def model : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => uniform01)

instance : IsProbabilityMeasure model := by
  unfold model
  infer_instance

/-- The limiting normalized multiplicities have independent exponential
laws with rates equal to the positive part sizes. -/
theorem model_law : ExpLaw model (fun ω k => baseX ω k / k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact ((measurable_baseX (t.1 + 1)).div_const ((t.1 + 1 : ℕ) : ℝ))
      measurableSet_Ici
  · intro ω k _
    exact div_nonneg (expQuantile_nonneg _) (Nat.cast_nonneg _)
  intro S hS a ha
  let T (k : ℕ) := expQuantile ⁻¹' Ici ((k : ℝ) * a k)
  have hT (k : ℕ) (_ : k ∈ S) : MeasurableSet (T k) :=
    measurable_expQuantile measurableSet_Ici
  have he : {ω | ∀ k ∈ S, a k ≤ baseX ω k / k} = Set.pi (S : Set ℕ) T := by
    ext ω
    rw [Set.mem_setOf_eq, Set.mem_pi]
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hS k hk
    rw [le_div_iff₀ hk', mul_comm]
    rfl
  rw [he, Measure.real, model, Measure.infinitePi_pi _ hT, ENNReal.toReal_prod,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun k hk =>
    uniform01_tail (mul_nonneg (Nat.cast_nonneg k) (ha k hk))

open Filter Topology in
theorem model_ae_tendsto_zero :
    ∀ᵐ ω ∂model, Tendsto (fun k => baseX ω k / k) atTop (𝓝 0) :=
  model_law.ae_tendsto_zero

/-- Every sample has bounded normalized coordinates, for each number of colours. -/
theorem model_bounded [Palette] :
    ∀ᵐ ω ∂model, ∃ C : ℝ, ∀ k : ℕ, ‖exponentialX ω k / k‖ ≤ C := by
  filter_upwards [model_law.ae_bounded] with ω hω
  obtain ⟨C,hC⟩ := hω
  have p := pal_real
  refine ⟨2*pal*|C|,fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp; positivity
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0:ℝ) < k := by linarith only [kp]
  rw [Real.norm_of_nonneg (div_nonneg (exponentialX_nonneg ω k) k0.le),div_le_iff₀ k0,
    exponentialX,div_le_iff₀ p]
  have b (i : ℕ) (hi : i ∈ Finset.range pal) : baseX ω (pal*k+i) ≤ 2*pal*|C| * k := by
    have ip : (i:ℝ) ≤ pal := by exact_mod_cast (Finset.mem_range.mp hi).le
    have j0 : (0:ℝ) < ((pal*k+i:ℕ):ℝ) := by
      push_cast; positivity
    have h := (div_le_iff₀ j0).mp (hC (pal*k+i))
    have s : ((pal*k+i:ℕ):ℝ) ≤ 2*pal*k := by
      push_cast
      have := mul_le_mul_of_nonneg_left kp p.le
      linarith only [ip,this]
    calc _ ≤ C*((pal*k+i:ℕ):ℝ) := h
      _ ≤ |C| * ((pal*k+i:ℕ):ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) j0.le
      _ ≤ |C| * (2*pal*k) := mul_le_mul_of_nonneg_left s (abs_nonneg _)
      _ = _ := by ring
  refine (Finset.sum_le_sum b).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

/-- Replace the first exponential coordinate that belongs to the part size `k`. -/
def swapX [Palette] (ω : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℕ → ℝ := Function.update ω (pal*k) u

/-- The coordinate at `k` after this replacement. -/
def movedX [Palette] (ω : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ := exponentialX (swapX ω k u) k

theorem swap_self [Palette] (ω : ℕ → ℝ) (k : ℕ) (u : ℝ) :
    exponentialX (swapX ω k u) k = movedX ω k u := rfl

theorem swap_other [Palette] (ω : ℕ → ℝ) {k i : ℕ} (h : i ≠ k) (u : ℝ) :
    exponentialX (swapX ω k u) i = exponentialX ω i := by
  unfold exponentialX
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have r' := Finset.mem_range.mp hr
  rw [baseX,baseX,swapX,Function.update_of_ne]
  intro e
  apply h
  have := congrArg (· / pal) e
  simpa [Nat.mul_add_div pal_pos,Nat.div_eq_of_lt r',Nat.mul_div_cancel_left _ pal_pos] using this

theorem moved_eq [Palette] (ω : ℕ → ℝ) (k : ℕ) (u : ℝ) :
    movedX ω k u = exponentialX ω k + (expQuantile u - baseX ω (pal*k))/pal := by
  unfold movedX exponentialX
  rw [← add_div]
  congr 1
  have z : 0 ∈ Finset.range pal := Finset.mem_range.mpr pal_pos
  rw [← Finset.add_sum_erase _ _ z,← Finset.add_sum_erase _ _ z]
  have e : ∑ i ∈ (Finset.range pal).erase 0, baseX (swapX ω k u) (pal*k+i) =
      ∑ i ∈ (Finset.range pal).erase 0, baseX ω (pal*k+i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.ne_of_mem_erase hi
    rw [baseX,baseX,swapX,Function.update_of_ne (by omega)]
  rw [e,baseX,swapX,add_zero,Function.update_self]
  ring

end Hopkins
