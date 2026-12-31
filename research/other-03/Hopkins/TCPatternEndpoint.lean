import Hopkins.TCPatternTest
import Hopkins.TCPatternPaper
import Hopkins.TCEndpoint

/-!
# Reduction to the local core and tail estimates

The remaining pattern test uses the fixed label threshold obtained
from the blocks. It does not involve an exterior sum, an exponential
weight on that sum, a tail saddle, or an unknown comparison scale.
-/
noncomputable section
namespace Hopkins
open Filter OPAC038 OPAC038.Singletons OPAC038.AllScale

theorem paperPatternWidth_top [Palette] {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L)
    (hj : 2 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      let u := pal*patternDegree q L j n
      0 < paperPatternWidth q L j n ∧ 8 ≤ (N u:ℝ) ∧ N u ≤ paperRank q L j n ∧
        paperPatternWidth q L j n ≤ ε * N u / 20 := by
  have hv := (v_small.comp (pal_tendsto.comp (patternDegree_tendsto hq hL hj))).eventually_lt_const
    (by positivity : 0 < ε/10)
  filter_upwards [paperPatternWidth_blocks hq hL hj, hv] with n h hn
  obtain ⟨h, hp, _, t, _, ⟨x,y,he⟩, _⟩ := h
  let u := pal*patternDegree q L j n
  have hr : paperRank q L j n = N u + B u + t.sum := by
    have h' := congrArg OPAC038.WindowLaw.rank he
    rw [chain_rank] at h'
    simpa only [OPAC038.WindowLaw.rank, List.length_append, List.length_singleton,
      Nat.add_sub_cancel] using h'
  refine ⟨hp, by linarith only [h.N_big, h.tall], by rw [hr]; exact (Nat.le_add_right (N u) (B u)).trans (Nat.le_add_right _ _), ?_⟩
  apply (tc_block_floor_bound h).trans
  change v u < ε/10 at hn
  linarith only [mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg (α := ℝ) (N u))]

theorem CoreTest.weaken {A : Layout} {L n : ℕ} {f : ℕ → ℕ} {ε η ε' η' b d : ℝ}
    (h : CoreTest A L n f ε η b d) (he : ε ≤ ε') (hη : η ≤ η') :
    CoreTest A L n f ε' η' b d := by
  obtain ⟨Z,J,S,G,H,R,hz,hS,hG,hsub,hM,hmain,hgood,hcenter,hα,hmid,hi,h₁,hR,hint,hfar⟩ := h
  refine ⟨Z,J,S,G,H,R,hz,hS,hG,hsub,hM,hmain,?_,fun x hx => (hcenter x hx).trans hη,
    hα,hmid,hi,h₁,hR,hint,hfar⟩
  intro x hx
  obtain ⟨u,δ,p,hu,hδ,hclose,hrad,hδ',hp,hH,htrace⟩ := hgood x hx
  refine ⟨u,δ,p,hu,hδ,hclose,fun i => (hrad i).trans he,hδ'.trans he,
    hp.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)), hH, ?_⟩
  exact fun k hk hk' hf => (htrace k hk hk' hf).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

/-- Open. Only one majorant inequality per nonempty subset of core labels
is required, with a fixed multiplier along the degree subsequence. -/
def PatternEstimate [Palette] : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
    (∀ i, f i ∈ columns (m i)) → TypicalSequence q L j m f →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ η : ℝ, 0 < η → η ≤ ε →
    ∃ R : ℝ, 0 ≤ R ∧ ∃ᶠ i in atTop,
      PatternTest (atLayout q L j (m i)) L (m i) (f i)
        (N (pal*patternDegree q L j (m i))) (paperPatternWidth q L j (m i)) R ε η

theorem core_estimate_of_patterns [Palette] (h : PatternEstimate) : CoreEstimate := by
  intro q hq L hL j hj m hm f hf hp ε hε η hη b hb d _
  let e := min ε (1/2)
  let a := min η e
  have he : 0 < e := lt_min hε (by norm_num)
  have ha : 0 < a := lt_min hη he
  obtain ⟨R,hR,hpat⟩ := h q hq L hL j hj m hm f hf hp e he (min_le_right _ _)
    a ha (min_le_right _ _)
  have hc := hm.tendsto_atTop.eventually (paperPatternCosts hq hL hj hR b 36 d)
  have hw := hm.tendsto_atTop.eventually (paperPatternWidth_top hq hL hj he)
  have hn := hm.tendsto_atTop.eventually (eventually_gt_atTop 0)
  apply (hpat.and_eventually (hc.and (hw.and hn))).mono
  rintro i ⟨hi,hci,⟨hwi,hNi,hri,hsi⟩,hni⟩
  exact (hi.core hL hni hb.le hR hwi.le hNi (Nat.cast_le.mpr hri) he (min_le_right _ _)
    (min_le_right _ _) hsi (hci _ le_rfl)).weaken (min_le_left _ _) (min_le_left _ _)

attribute [local instance] Palette.one in
theorem trace_limit_of_patterns (hp : PatternEstimate) (ht : TailEstimate) :
    Tendsto traceMaximum atTop (nhds 1) :=
  trace_limit_of_separate (core_estimate_of_patterns hp) ht

attribute [local instance] Palette.one in
theorem supremum_of_patterns (hp : PatternEstimate) (ht : TailEstimate) :
    IsLUB degreeMaxima 1 ∧ sSup degreeMaxima = 1 ∧ 1 ∉ degreeMaxima :=
  supremum_of_separate (core_estimate_of_patterns hp) ht

end Hopkins
