import Hopkins.CentralMargin
import Hopkins.OneEstimate

/-!
# A fixed accuracy test along subsequences suffices

There is no need to bound the exterior integral of the core density,
or to prove an error tending to zero. On every admissible sequence
it suffices to produce arbitrarily late terms with a fixed margin for
the central calculation and the exterior of the full integral.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory OPAC038 OPAC038.Singletons UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

def MarginAt {g g' : ℂ → ℂ} {p p' u v : ℝ} {a b : ℂ}
    (ha : PeakWitness g p u a) (hb : PeakWitness g' p' v b)
    (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (P : ℝ) : Prop :=
  let μ := coreMeasure A.H.length
  ∃ (Z : CoreTorus A.H.length → Fin A.H.length → ℂˣ)
    (J : CoreTorus A.H.length → ℂ) (S : Set (CoreTorus A.H.length)),
    CoreMoments μ Z J ∧ Margin μ (fun s => J s * symCore A L n f (Z s))
      (fun s => J s * symPeak ha hb A L n f (Z s)) S P

theorem margin_at_sign {g g' : ℂ → ℂ} {p p' u v : ℝ} {a b : ℂ}
    {ha : PeakWitness g p u a} {hb : PeakWitness g' p' v b}
    {A : Layout} {L n : ℕ} {f : ℕ → ℕ} {P : ℝ}
    (hn : 0 < n) (hp : 0 < P) (h : MarginAt ha hb A L n f P) :
    Character.value n (A.row L) f < 0 := by
  obtain ⟨Z,J,S,hz,hm⟩ := h
  have he := margin_negative (symCore_integrable A L n hn f hz)
    (sym_extraction ha hb A L n hn f hz).1 hp hm
  rw [(sym_extraction_real ha hb A L n hn f hz).2] at he
  exact_mod_cast he

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

def FrequentMargin (h : MovingSignData x q L j u v m f a b z w d) : Prop :=
  ∃ᶠ i in atTop, MarginAt h.left h.right (atLayout q L j (m i)) L (m i) (f i)
    (-(leadingScale q L j (m i) (f i) (z i) (w i) *
       (columnMultiplier (f i) q L j (m i) (z i) (w i)).re))

/-- OPEN. A sufficient fixed accuracy estimate for the actual averaged integrands. -/
def FixedMargin : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂model, ∀ u v,
    PairAt (exponentialX ω) q j u v → chebU u (L-1) * chebCube v (L-3) < 0 →
    ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
      (∀ i, f i ∈ columns (m i)) → TypicalSequence q L j m f →
      ProfileLimit (rootScale Limit.alpha) (exponentialX ω) m f →
      ∃ (a b : ℂ) (z w : ℕ → ℂ) (d : ℝ),
        ∃ h : MovingSignData (exponentialX ω) q L j u v m f a b z w d, FrequentMargin h

theorem frequent_margin_of_comparison (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (h : MovingSignData x q L j u v m f a b z w d)
    (hc : AlongPeaks h) : FrequentMargin h := by
  obtain ⟨Z,J,hc⟩ := hc
  have hd := h.negative
  have ht : Tendsto (fun i => (columnMultiplier (f i) q L j (m i) (z i) (w i)).re)
      atTop (𝓝 d) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp h.limit)
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  apply Eventually.frequently
  filter_upwards [hc (-d/8) (by linarith only [hd]),ht.eventually_lt_const
    (show d < d/2 by linarith only [hd]),hr.eventually (eventually_gt_atTop 0)] with i hi hB hr'
  obtain ⟨hz,hM,hmain,herr⟩ := hi
  have ht' := leadingScale_pos hr' (f i) (z i) (w i)
  refine ⟨Z i,J i,Set.univ,hz,MeasurableSet.univ,?_,?_,?_,?_⟩
  · rwa [setIntegral_univ]
  · rwa [setIntegral_univ,setIntegral_univ]
  · simp only [neg_neg,setIntegral_univ]
    apply herr.trans
    linarith only [mul_le_mul_of_nonneg_left hB.le (mul_pos ht' hM).le]
  · rw [Set.compl_univ,setIntegral_empty,setIntegral_univ]
    exact (div_pos (mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg ht'
      (hB.trans (by linarith only [hd])))) hM) (by norm_num)).le

theorem fixed_margin_of_comparison (e : IntegralComparison) : FixedMargin := by
  intro q hq L hL j hj
  filter_upwards [e q hq L hL j hj] with ω he
  intro u v h hneg m hm f hf ht hl
  obtain ⟨a,b,z,w,d,hs⟩ := moving_signed_multiplier hq hL hj h hneg hm hl
  exact ⟨a,b,z,w,d,hs,frequent_margin_of_comparison hq hL hj hm hs
    (he u v h hneg m hm f hf ht hl a b z w d hs)⟩

theorem cluster_sign_of_margin (hc : FixedMargin) : ClusterSignStatement := by
  intro q hq L hL j hj
  filter_upwards [hc q hq L hL j hj] with ω he
  intro u v h hneg m hm f hf ht hl
  by_contra hbad
  have hfreq : ∃ᶠ i in atTop, ¬ Character.value (m i) (actualRow q L j (m i)) (f i) < 0 := by
    intro hevent
    exact hbad (hevent.mono (fun _ hi => not_not.mp hi))
  obtain ⟨φ,hφ,hn⟩ := extraction_of_frequently_atTop hfreq
  have htyp : TypicalSequence q L j (m ∘ φ) (f ∘ φ) :=
    ⟨fun i => ht.1 (φ i),fun ε hε hε' => hφ.tendsto_atTop.eventually (ht.2 ε hε hε')⟩
  obtain ⟨B,hB⟩ := hl.2
  have hlim : ProfileLimit (rootScale Limit.alpha) (exponentialX ω) (m ∘ φ) (f ∘ φ) :=
    ⟨fun k hk => (hl.1 k hk).comp hφ.tendsto_atTop, B,fun i k => hB (φ i) k⟩
  obtain ⟨a,b,z,w,d,hs,hgood⟩ :=
    he u v h hneg (m ∘ φ) (hm.comp hφ) (f ∘ φ) (fun i => hf (φ i)) htyp hlim
  have hdeg := (hm.comp hφ).tendsto_atTop
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hdeg
  unfold FrequentMargin at hgood
  obtain ⟨i,hi,⟨_,hneg'⟩,hn',hr'⟩ := (hgood.and_eventually (hs.eventual.and
    ((hdeg.eventually (eventually_gt_atTop 0)).and (hr.eventually (eventually_gt_atTop 0))))).exists
  exact hn i (margin_at_sign hn' (neg_pos.mpr (mul_neg_of_pos_of_neg
    (leadingScale_pos hr' _ _ _) hneg')) hi)

theorem rows_of_margin (he : FixedMargin) (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, ∀ᶠ n in atTop,
      Reduction.Valid n (actualRow q L j n) ∧ b < share n (actualRow q L j n) := by
  obtain ⟨q,hq,L,hL,j,hj',hb'⟩ := model_selection b hb
  let S := {ω | ∃ u v, PairAt (exponentialX ω) q j u v ∧
    chebU u (L-1) * chebCube v (L-3) < 0}
  have hd : ∀ᵐ ω ∂model, ω ∈ S → SignInput (rootScale Limit.alpha) (exponentialX ω)
      (actualRow q L j) (prepared Tilt.ExactDegree.excluded q L j) := by
    filter_upwards [cluster_sign_of_margin he q hq L hL j hj'] with ω h
    rintro ⟨u,v,ha,hneg⟩ m hm f hf ht hl
    exact h u v ha hneg m hm f hf (typical_sequence hj' hm hf ht) hl
  have ht := transfer_by_counting (X := exponentialX) Limit.alpha_pos paper_partition_ratio
    model_law (paper_prepared q L j hj') hd hb'
  refine ⟨q,hq,L,hL,j,hj',?_⟩
  filter_upwards [paper_layout_fits q hq L hL j hj',ht] with n hn hn'
  exact ⟨Layout.valid hL hn,hn'⟩

theorem trace_limit_of_margin (he : FixedMargin) : Tendsto traceMaximum atTop (𝓝 1) := by
  apply traceMaximum_of_limit
  apply maxShare_tendsto
  intro b hb
  obtain ⟨q,_,L,_,j,_,hw⟩ := rows_of_margin he b hb
  exact hw.mono fun n h => ⟨actualRow q L j n,h⟩

end Hopkins
