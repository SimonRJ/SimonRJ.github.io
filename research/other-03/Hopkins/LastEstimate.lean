import Hopkins.FromBoundary
import Hopkins.MovingSign
import Hopkins.LeadingScale
import Hopkins.CoreError
import Hopkins.PeakInvariant

/-!
# An explicit remaining integral estimate

Unlike an expansion with free weights, the signed amplitude and scale
are fixed by formulas. The two integrands are specific Laurent averages.
The integration rule must reproduce every Laurent monomial. One sequence
of rules must work for all required error tolerances.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory OPAC038 OPAC038.Singletons UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

/-- The unknown bound is on the absolute integral of the *difference*.
The central mass and the full integrand are computed on the same chart. -/
def CoreComparison {g g' : ℂ → ℂ} {p p' u v : ℝ} {a b : ℂ}
    (ha : PeakWitness g p u a) (hb : PeakWitness g' p' v b)
    (A : Layout) (L n : ℕ) (f : ℕ → ℕ)
    (Z : CoreTorus A.H.length → Fin A.H.length → ℂˣ)
    (J : CoreTorus A.H.length → ℂ) (B T ε : ℝ) : Prop :=
  let μ := coreMeasure A.H.length
  let U := fun s => J s * symCore A L n f (Z s)
  let V := fun s => J s * symPeak ha hb A L n f (Z s)
  let M := ∫ s, ‖U s‖ ∂μ
  CoreMoments μ Z J ∧ 0 < M ∧ M / 2 ≤ (∫ s, (U s).re ∂μ) ∧
    (∫ s, ‖V s - ((T*B:ℝ):ℂ) * U s‖ ∂μ) ≤ ε * (T*M)

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

def AlongPeaks [Palette] (h : MovingSignData x q L j u v m f a b z w d) : Prop :=
  ∃ (Z : ∀ i, CoreTorus (paperRank q L j (m i)) → Fin (paperRank q L j (m i)) → ℂˣ)
    (J : ∀ i, CoreTorus (paperRank q L j (m i)) → ℂ),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      CoreComparison h.left h.right (atLayout q L j (m i)) L (m i) (f i) (Z i) (J i)
        (columnMultiplier (f i) q L j (m i) (z i) (w i)).re
        (leadingScale q L j (m i) (f i) (z i) (w i)) ε

/-- OPEN. It suffices to prove the explicit L¹ estimates along each choice
of the actual moving saddles. The saddle existence and sign are proved
separately by moving_signed_multiplier. -/
def IntegralComparison [Palette] : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂model, ∀ u v,
    PairAt (exponentialX ω) q j u v → chebU u (L-1) * chebCube v (L-3) < 0 →
    ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
      (∀ i, f i ∈ columns (m i)) → TypicalSequence q L j m f →
      ProfileLimit (stretch Limit.alpha) (exponentialX ω) m f →
      ∀ (a b : ℂ) (z w : ℕ → ℂ) (d : ℝ),
        ∀ h : MovingSignData (exponentialX ω) q L j u v m f a b z w d, AlongPeaks h

theorem sign_from_comparison [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (h : MovingSignData x q L j u v m f a b z w d)
    (hc : AlongPeaks h) (hd : d < 0) :
    ∀ᶠ i in atTop, Character.value (m i) (actualRow q L j (m i)) (f i) < 0 := by
  obtain ⟨Z,J,hc⟩ := hc
  let ε := -d / 8
  have hp : 0 < ε := by unfold ε; linarith
  have ht : Tendsto (fun i => (columnMultiplier (f i) q L j (m i) (z i) (w i)).re)
      atTop (𝓝 d) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp h.limit)
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  filter_upwards [hc ε hp,ht.eventually_lt_const (show d < d/2 by linarith),
    hm.tendsto_atTop.eventually (eventually_gt_atTop 0),hr.eventually (eventually_gt_atTop 0)]
    with i hi hi' hn hr'
  obtain ⟨hz,hM,hmain,herr⟩ := hi
  exact core_error_sign h.left h.right (atLayout q L j (m i)) L (m i) hn (f i) hz
    (columnMultiplier (f i) q L j (m i) (z i) (w i)).re
    (leadingScale q L j (m i) (f i) (z i) (w i)) ε
    (leadingScale_pos hr' _ _ _) hM hmain herr (by unfold ε; linarith only [hd,hi']) hp.le

theorem cluster_sign_of_comparison [Palette] (hc : IntegralComparison) : ClusterSignStatement := by
  intro q hq L hL j hj
  filter_upwards [hc q hq L hL j hj] with ω he
  intro u v h hneg m hm f hf ht hl
  obtain ⟨a,b,z,w,d,hs⟩ := moving_signed_multiplier hq hL hj h hneg.ne hm hl
  exact sign_from_comparison hq hL hj hm hs (he u v h hneg m hm f hf ht hl a b z w d hs)
    (neg_of_mul_pos_left hs.sign hneg.le)

attribute [local instance] Palette.one in
/-- A conditional statement for one deterministic triple and all large degrees. -/
theorem rows_from_estimates (ho : PathOscillation) (hj : JoinContours)
    (he : IntegralComparison) (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, ∀ᶠ n in atTop,
      Reduction.Valid n (actualRow q L j n) ∧ b < share n (actualRow q L j n) := by
  obtain ⟨q,hq,L,hL,j,hj',hb'⟩ := select_after_joining ho hj b hb
  let S := {ω | ∃ u v, PairAt (exponentialX ω) q j u v ∧
    chebU u (L-1) * chebCube v (L-3) < 0}
  have hd : ∀ᵐ ω ∂model, ω ∈ S → SignInput (rootScale Limit.alpha) (exponentialX ω)
      (actualRow q L j) (prepared Tilt.ExactDegree.excluded q L j) := by
    filter_upwards [cluster_sign_of_comparison he q hq L hL j hj'] with ω h
    rintro ⟨u,v,ha,hneg⟩ m hm f hf ht hl
    exact h u v ha hneg m hm f hf (typical_sequence ht) (by rwa [stretch_one])
  have ht := transfer_by_counting (X := exponentialX) Limit.alpha_pos paper_partition_ratio
    law_one (paper_prepared q L j hj') hd hb'
  refine ⟨q,hq,L,hL,j,hj',?_⟩
  filter_upwards [paper_layout_fits q hq L hL j hj',ht] with n hn hn'
  exact ⟨Layout.valid hL hn,hn'⟩

attribute [local instance] Palette.one in
theorem trace_limit_from_estimates (ho : PathOscillation) (hj : JoinContours)
    (he : IntegralComparison) : Tendsto traceMaximum atTop (𝓝 1) := by
  apply traceMaximum_of_limit
  apply maxShare_tendsto
  intro b hb
  obtain ⟨q,_,L,_,j,_,hw⟩ := rows_from_estimates ho hj he b hb
  exact hw.mono fun n h => ⟨actualRow q L j n,h⟩

end Hopkins
