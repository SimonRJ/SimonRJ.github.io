import Hopkins.Endpoint
import Mathlib.Probability.Independence.ZeroOne

/-!
# Zero-one law for the endpoint fluctuation event

The edge sum at t uses only coordinates from t onwards. Shifting the
outer limsup past any fixed index therefore places the resulting event
in the tail σ-algebra. Independence follows from the cylinder law of
the actual countable product space.
-/
namespace Hopkins
open Filter MeasureTheory ProbabilityTheory Set

/-- The σ-algebra observed by a single coordinate. -/
def coordinateSigma (k : ℕ) : MeasurableSpace (ℕ → ℝ) :=
  MeasurableSpace.comap (fun ω => ω k) inferInstance

theorem coordinateSigma_le (k : ℕ) :
    coordinateSigma k ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  (measurable_pi_apply k).comap_le

theorem model_iIndep : iIndep coordinateSigma model := by
  have he : iIndepFun (fun k : ℕ => fun ω : ℕ → ℝ => ω k) model := by
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s sets hs
    have eq : (⋂ i ∈ s, (fun ω : ℕ → ℝ => ω i) ⁻¹' sets i) = Set.pi (s : Set ℕ) sets := by
      ext ω
      simp only [mem_iInter,mem_preimage,Set.mem_pi,Finset.mem_coe]
    rw [eq,model,Measure.infinitePi_pi _ hs]
    apply Finset.prod_congr rfl
    intro k hk
    have hz : (fun ω : ℕ → ℝ => ω k) ⁻¹' sets k =
        Set.pi (({k} : Finset ℕ) : Set ℕ) (fun _ => sets k) := by
      ext ω
      simp
    rw [hz,Measure.infinitePi_pi _ (fun _ _ => hs k hk), Finset.prod_singleton]
  exact (iIndepFun_iff_iIndep _ _ _).mp he

private theorem measurable_edgeSum_of [Palette] (η : ℝ) (t N : ℕ)
    {m : MeasurableSpace (ℕ → ℝ)} (hm : ∀ k ≥ t, coordinateSigma k ≤ m) :
    Measurable[m] (edgeSum η t N) := by
  apply Finset.measurable_sum
  intro k hk
  have he (i : ℕ) : Measurable[m] (fun ω : ℕ → ℝ => ω (pal*k+i)) :=
    Measurable.of_comap_le (hm _ (((Finset.mem_Ico.mp hk).1.trans
      (Nat.le_mul_of_pos_left k pal_pos)).trans (Nat.le_add_right _ i)))
  exact (((Finset.measurable_sum _ fun i _ =>
    measurable_expQuantile.comp (he i)).div_const _).sub_const _).const_mul _

theorem measurable_edgeSum [Palette] (η : ℝ) (t N : ℕ) : Measurable (edgeSum η t N) :=
  measurable_edgeSum_of η t N (fun k _ => coordinateSigma_le k)

theorem measurableSet_edgeSum [Palette] (η : ℝ) (t N : ℕ) :
    MeasurableSet {ω | edgeStep < edgeSum η t N ω} :=
  measurableSet_lt measurable_const (measurable_edgeSum η t N)

theorem edgeFreq_eq_limsup [Palette] (η : ℝ) (t : ℕ) :
    {ω | ∃ᶠ N in atTop, edgeStep < edgeSum η t N ω} =
      limsup (fun N => {ω | edgeStep < edgeSum η t N ω}) atTop := by
  ext ω
  rw [mem_limsup_iff_frequently_mem]; rfl

theorem measurableSet_edgeFreq [Palette] (η : ℝ) (t : ℕ) :
    MeasurableSet {ω | ∃ᶠ N in atTop, edgeStep < edgeSum η t N ω} := by
  rw [edgeFreq_eq_limsup]
  exact MeasurableSet.measurableSet_limsup (measurableSet_edgeSum η t)

theorem edgeEvent_eq_limsup [Palette] (η : ℝ) :
    edgeEvent η = limsup (fun t => {ω | ∃ᶠ N in atTop, edgeStep < edgeSum η t N ω}) atTop := by
  ext ω
  rw [mem_limsup_iff_frequently_mem]; rfl

theorem measurableSet_edgeEvent [Palette] (η : ℝ) : MeasurableSet (edgeEvent η) := by
  rw [edgeEvent_eq_limsup]
  exact MeasurableSet.measurableSet_limsup (measurableSet_edgeFreq η)

/-- The cutoffs obtained by shifting the outer limsup are independent of ω. -/
theorem edge_tail_measurable [Palette] (η : ℝ) :
    MeasurableSet[limsup coordinateSigma atTop] (edgeEvent η) := by
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  letI : MeasurableSpace (ℕ → ℝ) := ⨆ i, ⨆ (_ : i ≥ n), coordinateSigma i
  rw [edgeEvent_eq_limsup, ← limsup_nat_add _ n]
  apply MeasurableSet.measurableSet_limsup
  intro t
  rw [edgeFreq_eq_limsup]
  apply MeasurableSet.measurableSet_limsup
  intro N
  apply measurableSet_lt measurable_const
  apply measurable_edgeSum_of
  intro k hk
  exact le_iSup_of_le k (le_iSup_of_le (show k ≥ n by omega) le_rfl)

theorem edge_zero_one [Palette] (η : ℝ) : model (edgeEvent η) = 0 ∨ model (edgeEvent η) = 1 :=
  measure_zero_or_one_of_measurableSet_limsup_atTop coordinateSigma_le model_iIndep
    (edge_tail_measurable η)

end Hopkins
