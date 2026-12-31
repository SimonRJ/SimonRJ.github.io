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
    (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (e P : ℝ) : Prop :=
  let μ := coreMeasure A.H.length
  ∃ (Z : CoreTorus A.H.length → Fin A.H.length → ℂˣ)
    (J : CoreTorus A.H.length → ℂ) (S : Set (CoreTorus A.H.length)),
    CoreMoments μ Z J ∧ Margin μ (fun s => J s * symCore A L n f (Z s))
      (fun s => J s * symPeak ha hb A L n f (Z s)) S e P

theorem margin_at_sign {g g' : ℂ → ℂ} {p p' u v : ℝ} {a b : ℂ}
    {ha : PeakWitness g p u a} {hb : PeakWitness g' p' v b}
    {A : Layout} {L n : ℕ} {f : ℕ → ℕ} {e P : ℝ} (e1 : e = 1 ∨ e = -1)
    (hn : 0 < n) (hp : 0 < P) (h : MarginAt ha hb A L n f e P) :
    0 < e * (Character.value n (A.row L) f : ℝ) := by
  obtain ⟨Z,J,S,hz,hm⟩ := h
  have he := margin_sign e1 (symCore_integrable A L n hn f hz)
    (sym_extraction ha hb A L n hn f hz).1 hp hm
  rw [(sym_extraction_real ha hb A L n hn f hz).2] at he
  exact he

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

def FrequentMargin [Palette] (h : MovingSignData x q L j u v m f a b z w d) : Prop :=
  ∃ᶠ i in atTop, MarginAt h.left h.right (atLayout q L j (m i)) L (m i) (f i)
    (d/|d|) (leadingScale q L j (m i) (f i) (z i) (w i) *
       |(columnMultiplier (f i) q L j (m i) (z i) (w i)).re|)

theorem unit_sign {d : ℝ} (h : d ≠ 0) : d/|d| = 1 ∨ d/|d| = -1 := by
  rcases lt_or_gt_of_ne h with h | h
  · right; rw [abs_of_neg h,div_neg,div_self h.ne]
  · left; rw [abs_of_pos h,div_self h.ne']

/-- OPEN. A sufficient fixed accuracy estimate for the actual averaged integrands. -/
def FixedMargin [Palette] : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂model, ∀ u v,
    PairAt (exponentialX ω) q j u v → chebU u (L-1) * chebCube v (L-3) ≠ 0 →
    ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
      (∀ i, f i ∈ columns (m i)) → TypicalSequence q L j m f →
      ProfileLimit (stretch Limit.alpha) (exponentialX ω) m f →
      ∃ (a b : ℂ) (z w : ℕ → ℂ) (d : ℝ),
        ∃ h : MovingSignData (exponentialX ω) q L j u v m f a b z w d, FrequentMargin h

/-- The sign of the actual coefficient is the sign of the two polynomials. -/
def ClusterSign [Palette] : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂model, ∀ u v,
    PairAt (exponentialX ω) q j u v → chebU u (L-1) * chebCube v (L-3) ≠ 0 →
    ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
      (∀ i, f i ∈ columns (m i)) → TypicalSequence q L j m f →
      ProfileLimit (stretch Limit.alpha) (exponentialX ω) m f →
      ∀ᶠ i in atTop, 0 < chebU u (L-1) * chebCube v (L-3) *
        (Character.value (m i) (actualRow q L j (m i)) (f i) : ℝ)

theorem sign_of_margin [Palette] (hc : FixedMargin) : ClusterSign := by
  intro q hq L hL j hj
  filter_upwards [hc q hq L hL j hj] with ω he
  intro u v h hne m hm f hf ht hl
  by_contra hbad
  obtain ⟨φ,hφ,hn⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  have htyp : TypicalSequence q L j (m ∘ φ) (f ∘ φ) :=
    fun i => ht (φ i)
  obtain ⟨B,hB⟩ := hl.2
  have hlim : ProfileLimit (stretch Limit.alpha) (exponentialX ω) (m ∘ φ) (f ∘ φ) :=
    ⟨fun k hk => (hl.1 k hk).comp hφ.tendsto_atTop, B,fun i k => hB (φ i) k⟩
  obtain ⟨a,b,z,w,d,hs,hgood⟩ :=
    he u v h hne (m ∘ φ) (hm.comp hφ) (f ∘ φ) (fun i => hf (φ i)) htyp hlim
  have hdeg := (hm.comp hφ).tendsto_atTop
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hdeg
  unfold FrequentMargin at hgood
  obtain ⟨i,hi,⟨_,hre⟩,hn',hr'⟩ := (hgood.and_eventually (hs.eventual.and
    ((hdeg.eventually (eventually_gt_atTop 0)).and (hr.eventually (eventually_gt_atTop 0))))).exists
  have key := margin_at_sign (unit_sign hs.ne_zero) hn' (mul_pos (leadingScale_pos hr' _ _ _)
    (abs_pos.mpr (right_ne_zero_of_mul hre.ne'))) hi
  refine hn i ?_
  have a0 := abs_pos.mpr hs.ne_zero
  have k2 : 0 < d * (Character.value (m (φ i)) (actualRow q L j (m (φ i))) (f (φ i)) : ℝ) := by
    have := mul_pos a0 key
    rwa [← mul_assoc,mul_div_cancel₀ _ a0.ne'] at this
  have := mul_pos hs.sign k2
  have d2 := mul_self_pos.mpr hs.ne_zero
  have e : d * (chebU u (L-1) * chebCube v (L-3)) *
      (d * (Character.value (m (φ i)) (actualRow q L j (m (φ i))) (f (φ i)) : ℝ)) =
      d*d * (chebU u (L-1) * chebCube v (L-3) *
        (Character.value (m (φ i)) (actualRow q L j (m (φ i))) (f (φ i)) : ℝ)) := by ring
  rw [e] at this
  exact pos_of_mul_pos_right this d2.le

theorem cluster_sign_of_margin [Palette] (hc : FixedMargin) : ClusterSignStatement := by
  intro q hq L hL j hj
  filter_upwards [sign_of_margin hc q hq L hL j hj] with ω he
  intro u v h hneg m hm f hf ht hl
  filter_upwards [he u v h hneg.ne m hm f hf ht hl] with i hi
  exact_mod_cast neg_of_mul_pos_right hi hneg.le

attribute [local instance] Palette.one in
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
    exact h u v ha hneg m hm f hf (typical_sequence ht) (by rwa [stretch_one])
  have ht := transfer_by_counting (X := exponentialX) Limit.alpha_pos paper_partition_ratio
    law_one (paper_prepared q L j hj') hd hb'
  refine ⟨q,hq,L,hL,j,hj',?_⟩
  filter_upwards [paper_layout_fits q hq L hL j hj',ht] with n hn hn'
  exact ⟨Layout.valid hL hn,hn'⟩

attribute [local instance] Palette.one in
theorem trace_limit_of_margin (he : FixedMargin) : Tendsto traceMaximum atTop (𝓝 1) := by
  apply traceMaximum_of_limit
  apply maxShare_tendsto
  intro b hb
  obtain ⟨q,_,L,_,j,_,hw⟩ := rows_of_margin he b hb
  exact hw.mono fun n h => ⟨actualRow q L j n,h⟩

end Hopkins
