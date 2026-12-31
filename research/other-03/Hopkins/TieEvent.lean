import Hopkins.SimpleEvent
import Hopkins.Contour

/-!
# Measurable detection of a critical-height tie

For two prescribed points the two simplicity conditions are strict
inequalities. We express each using an extra variable for a multiplicative
inverse. This leaves only zero tests over a sample-independent open set.
-/
noncomputable section
namespace Hopkins
open Set Filter Topology MeasureTheory

def TieEvent [Palette] (q k : ℕ) : Set (ℕ → ℝ) :=
  boundedSamples ∩ {ω | let g := limitPhase (exponentialX ω) 1
    ∃ z ∈ Metric.ball (0 : ℂ) 1, ∃ w ∈ Metric.ball (0 : ℂ) 1,
      z ≠ 0 ∧ w ≠ 0 ∧ (z ^ k).re ≠ (w ^ k).re ∧
      z * deriv g z = (q : ℂ) ∧ w * deriv g w = (q : ℂ) ∧
      z ^ 2 * deriv (deriv g) z + q ≠ 0 ∧ w ^ 2 * deriv (deriv g) w + q ≠ 0 ∧
      cost g q z = cost g q w}

theorem mem_tieEvent [Palette] {ω : ℕ → ℝ} (hω : ∃ C : ℝ, ∀ k : ℕ, ‖exponentialX ω k / k‖ ≤ C)
    (q k : ℕ) :
    ω ∈ TieEvent q k ↔
      ∃ z ∈ Metric.ball (0 : ℂ) 1, ∃ w ∈ Metric.ball (0 : ℂ) 1,
        z ≠ 0 ∧ w ≠ 0 ∧ (z ^ k).re ≠ (w ^ k).re ∧
        z * deriv (limitPhase (exponentialX ω) 1) z = (q : ℂ) ∧
        w * deriv (limitPhase (exponentialX ω) 1) w = (q : ℂ) ∧
        z ^ 2 * deriv (deriv (limitPhase (exponentialX ω) 1)) z + q ≠ 0 ∧
        w ^ 2 * deriv (deriv (limitPhase (exponentialX ω) 1)) w + q ≠ 0 ∧
        cost (limitPhase (exponentialX ω) 1) q z = cost (limitPhase (exponentialX ω) 1) q w :=
  ⟨fun h => h.2,fun h => ⟨hω,h⟩⟩

private abbrev Candidates := ℂ × ℂ × ℂ × ℂ

private def tieDomain (k : ℕ) : Set Candidates :=
  {t | t.1 ∈ Metric.ball (0 : ℂ) 1 ∧ t.2.1 ∈ Metric.ball (0 : ℂ) 1 ∧
    t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ (t.1 ^ k).re ≠ (t.2.1 ^ k).re}

private theorem tieDomain_open (k : ℕ) : IsOpen (tieDomain k) := by
  have hz : Continuous (fun t : Candidates => t.1) := continuous_fst
  have hw : Continuous (fun t : Candidates => t.2.1) := continuous_fst.comp continuous_snd
  apply IsOpen.and (Metric.isOpen_ball.preimage hz)
  apply IsOpen.and (Metric.isOpen_ball.preimage hw)
  apply IsOpen.and (isOpen_ne_fun hz continuous_const)
  apply IsOpen.and (isOpen_ne_fun hw continuous_const)
  exact isOpen_ne_fun (Complex.continuous_re.comp (hz.pow k))
    (Complex.continuous_re.comp (hw.pow k))

private def testResidual (q : ℕ) (g d e : ℂ → ℂ) (t : Candidates) : ℝ :=
  ‖t.1 * d t.1 - q‖ + (‖t.2.1 * d t.2.1 - q‖ +
    (‖t.2.2.1 * (t.1 ^ 2 * e t.1 + q) - 1‖ + (‖t.2.2.2 * (t.2.1 ^ 2 * e t.2.1 + q) - 1‖ +
    ‖cost g q t.1 - cost g q t.2.1‖)))

private theorem testResidual_zero (q : ℕ) (g d e : ℂ → ℂ) (t : Candidates) :
    testResidual q g d e t = 0 ↔
      t.1 * d t.1 = q ∧ t.2.1 * d t.2.1 = q ∧
      t.2.2.1 * (t.1 ^ 2 * e t.1 + q) = 1 ∧
      t.2.2.2 * (t.2.1 ^ 2 * e t.2.1 + q) = 1 ∧ cost g q t.1 = cost g q t.2.1 := by
  unfold testResidual
  rw [add_eq_zero_iff_of_nonneg (norm_nonneg _) (by positivity),
    add_eq_zero_iff_of_nonneg (norm_nonneg _) (by positivity),
    add_eq_zero_iff_of_nonneg (norm_nonneg _) (by positivity),
    add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)]
  simp only [norm_sub_eq_zero_iff]

private theorem testResidual_cont (q k : ℕ) {g d e : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball 0 1)) (hd : ContinuousOn d (Metric.ball 0 1))
    (he : ContinuousOn e (Metric.ball 0 1)) :
    ContinuousOn (testResidual q g d e) (tieDomain k) := by
  have hz : ContinuousOn (fun t : Candidates => t.1) (tieDomain k) :=
    continuous_fst.continuousOn
  have hw : ContinuousOn (fun t : Candidates => t.2.1) (tieDomain k) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have ha : ContinuousOn (fun t : Candidates => t.2.2.1) (tieDomain k) := by fun_prop
  have hb : ContinuousOn (fun t : Candidates => t.2.2.2) (tieDomain k) := by fun_prop
  have hzm : MapsTo (fun t : Candidates => t.1) (tieDomain k) (Metric.ball (0:ℂ) 1) :=
    fun _ ht => ht.1
  have hwm : MapsTo (fun t : Candidates => t.2.1) (tieDomain k) (Metric.ball (0:ℂ) 1) :=
    fun _ ht => ht.2.1
  have hcost (f : Candidates → ℂ) (hf : ContinuousOn f (tieDomain k))
      (hm : MapsTo f (tieDomain k) (Metric.ball 0 1))
      (hne : ∀ t ∈ tieDomain k, f t ≠ 0) :
      ContinuousOn (fun t => cost g q (f t)) (tieDomain k) :=
    (Complex.continuous_re.comp_continuousOn (hg.comp hf hm)).sub
      (continuousOn_const.mul (hf.norm.log (fun t ht => norm_ne_zero_iff.mpr (hne t ht))))
  have hcz := hcost _ hz hzm (fun _ ht => ht.2.2.1)
  have hcw := hcost _ hw hwm (fun _ ht => ht.2.2.2.1)
  unfold testResidual
  apply ContinuousOn.add ((hz.mul (hd.comp hz hzm)).sub continuousOn_const).norm
  apply ContinuousOn.add ((hw.mul (hd.comp hw hwm)).sub continuousOn_const).norm
  apply ContinuousOn.add
    ((ha.mul (((hz.pow 2).mul (he.comp hz hzm)).add continuousOn_const)).sub continuousOn_const).norm
  apply ContinuousOn.add
    ((hb.mul (((hw.pow 2).mul (he.comp hw hwm)).add continuousOn_const)).sub continuousOn_const).norm
  exact (hcz.sub hcw).norm

theorem measurableSet_tieEvent [Palette] (q k : ℕ) : MeasurableSet (TieEvent q k) := by
  let G (ω : ℕ → ℝ) (z : ℂ) :=
    boundedSamples.indicator (fun u => limitPhase (exponentialX u) 1 z) ω
  let D (ω : ℕ → ℝ) (z : ℂ) :=
    boundedSamples.indicator (fun u => deriv (limitPhase (exponentialX u) 1) z) ω
  let E (ω : ℕ → ℝ) (z : ℂ) :=
    boundedSamples.indicator (fun u => deriv (deriv (limitPhase (exponentialX u) 1)) z) ω
  let F (ω : ℕ → ℝ) := testResidual q (G ω) (D ω) (E ω)
  have hmeas : MeasurableSet {ω | ∃ t ∈ tieDomain k, F ω t = 0} := by
    apply measurableSet_parameter_zero (sigmaCompact_open (tieDomain_open k)) F
    · intro ω t _
      unfold F testResidual
      positivity
    · intro ω
      by_cases hω : ω ∈ boundedSamples
      · simp only [F,G,D,E,indicator_of_mem hω]
        obtain ⟨C,hC⟩ := hω
        have ha := limitPhase_analytic hC 1
        exact testResidual_cont q k ha.continuousOn ha.deriv.continuousOn
          ha.deriv.deriv.continuousOn
      · simp only [F,G,D,E,indicator_of_not_mem hω]
        exact testResidual_cont q k continuousOn_const continuousOn_const continuousOn_const
    · intro t ht
      have hz := mem_ball_zero_iff.mp ht.1
      have hw := mem_ball_zero_iff.mp ht.2.1
      have hcost (z : ℂ) (hu : ‖z‖ < 1) : Measurable (fun ω => cost (G ω) q z) :=
        (Complex.measurable_re.comp (measurable_phase_eval hu)).sub_const _
      apply Measurable.add (((measurable_phase_deriv_eval hz).const_mul _).sub_const _).norm
      apply Measurable.add (((measurable_phase_deriv_eval hw).const_mul _).sub_const _).norm
      apply Measurable.add
        (((((measurable_phase_second_eval hz).const_mul _).add_const _).const_mul _).sub_const _).norm
      apply Measurable.add
        (((((measurable_phase_second_eval hw).const_mul _).add_const _).const_mul _).sub_const _).norm
      exact ((hcost _ hz).sub (hcost _ hw)).norm
  apply (measurableSet_boundedSamples.inter hmeas).congr
  ext ω
  by_cases hω : ω ∈ boundedSamples
  · rw [mem_tieEvent hω, mem_inter_iff, and_iff_right hω, mem_setOf_eq]
    simp only [F,G,D,E,indicator_of_mem hω,testResidual_zero]
    constructor
    · rintro ⟨⟨z,w,a,b⟩,⟨hz,hw,hz0,hw0,hk⟩,he,hf,ha,hb,hg⟩
      refine ⟨z,hz,w,hw,hz0,hw0,hk,he,hf,?_,?_,hg⟩
      · intro hc
        simp [hc] at ha
      · intro hc
        simp [hc] at hb
    · rintro ⟨z,hz,w,hw,hz0,hw0,hk,he,hf,ha,hb,hg⟩
      exact ⟨⟨z,w,_,_⟩,⟨hz,hw,hz0,hw0,hk⟩,he,hf,inv_mul_cancel₀ ha,inv_mul_cancel₀ hb,hg⟩
  · simp [TieEvent,hω]

end Hopkins
