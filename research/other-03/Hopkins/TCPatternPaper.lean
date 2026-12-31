import Hopkins.TCPatternWidth
import Hopkins.TCPatternCore
import Hopkins.TCReduction

/-!
# Both exterior counting costs for the manuscript layout

The degree inside the width calculation has the singleton restored.
The degree in the padding factor and both tail floors is the original n.
The bound holds for every choice of width at least the common lower bound.
-/
noncomputable section
namespace Hopkins
open Real Filter Topology OPAC038.AllScale

variable {q L j : ℕ}

theorem paperPatternWidth_ratios [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    Tendsto (fun n => paperPatternWidth q L j n / Real.log (paperRank q L j n)) atTop atTop ∧
    Tendsto (fun n => paperPatternWidth q L j n ^ 2 /
      ((paperRank q L j n : ℝ) * Real.log n)) atTop atTop := by
  have hu : Tendsto (fun n => Tn (pal*patternDegree q L j n) / 48) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (T_large.comp (pal_tendsto.comp (patternDegree_tendsto hq hL hj))).atTop_mul_const (by norm_num)
  have hd : ∀ᶠ n in atTop, n ≤ 2 * (pal*patternDegree q L j n) := by
    filter_upwards [(paper_layout_degree q hq L hL j hj).eventually_const_lt
      (by norm_num : (1:ℝ)/2 < 1), eventually_gt_atTop 0] with n hi hn
    have hh := (lt_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mp hi
    have h2 : n ≤ 2 * patternDegree q L j n := by
      exact_mod_cast (show (n:ℝ) ≤ 2 * (patternDegree q L j n : ℝ) by
        unfold patternDegree; linarith only [hh])
    exact h2.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ pal_pos))
  have he : ∀ᶠ n in atTop, Tn (pal*patternDegree q L j n) / 48 ≤
      paperPatternWidth q L j n / Real.log (paperRank q L j n) ∧
      Tn (pal*patternDegree q L j n) / 48 ≤ paperPatternWidth q L j n ^ 2 /
      ((paperRank q L j n : ℝ) * Real.log n) := by
    filter_upwards [paperPatternWidth_blocks hq hL hj, hd, tc_length_eventually hq hL hj,
      (paper_layout_rank_grows q hq L hL j hj).eventually (eventually_gt_atTop 1)]
      with n hi hn hrn hr
    exact tc_pattern_width_growth hi.1 (Nat.one_lt_cast.mpr hr) hrn hn hi.2.2.1
  exact ⟨tendsto_atTop_mono' atTop (he.mono fun _ h => h.1) hu,
    tendsto_atTop_mono' atTop (he.mono fun _ h => h.2) hu⟩

theorem tc_paper_tail_linear [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    ∃ c : ℝ, ∀ᶠ n in atTop, (paperTailDegree q L j n : ℝ) ≤ c * paperRank q L j n := by
  obtain ⟨h₁, h₂⟩ := paper_layout_ratios q hq L hL j hj
  refine ⟨2 * ((q:ℝ) + 1/j + 1) + 6 * (q+1) + 2 * L, ?_⟩
  filter_upwards [h₁.eventually_lt_const (lt_add_one _), h₂.eventually_lt_const (lt_add_one _),
    (paper_layout_rank_grows q hq L hL j hj).eventually (eventually_ge_atTop 1)]
    with n hi hi' hr
  have hr' : 1 ≤ (paperRank q L j n : ℝ) := Nat.one_le_cast.mpr hr
  have hp := zero_lt_one.trans_le hr'
  unfold paperTailDegree tailDegree
  dsimp only
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
  push_cast
  linarith only [(div_lt_iff₀ hp).mp hi, (div_lt_iff₀ hp).mp hi',
    mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α := ℝ) L)]

theorem PatternCosts.mono {r n d : ℕ} {m m' R B Q D : ℝ}
    (h : PatternCosts r n d m R B Q D) (hR : 0 ≤ R) (hm : 0 ≤ m) (hmm : m ≤ m') :
    PatternCosts r n d m' R B Q D := by
  constructor
  · apply le_trans _ h.1
    apply mul_le_mul_of_nonneg_left _ hR
    unfold patternCost
    gcongr
  · apply le_trans _ h.2
    have hp : 0 ≤ farFactor r n d := by unfold farFactor; positivity
    unfold farPatternCost
    gcongr

theorem paperPatternCosts [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    {R : ℝ} (hR : 0 ≤ R) (B Q D : ℝ) :
    ∀ᶠ n in atTop, ∀ m : ℝ, paperPatternWidth q L j n ≤ m →
      PatternCosts (paperRank q L j n) n (paperTailDegree q L j n) m R B Q D := by
  obtain ⟨hm, hm'⟩ := paperPatternWidth_ratios hq hL hj
  obtain ⟨c, hc⟩ := tc_paper_tail_linear hq hL hj
  have ht := tc_pattern_costs_eventually (n := fun n => n)
    (paper_layout_rank_grows q hq L hL j hj) tendsto_id hm hm' hR B Q D c
  filter_upwards [ht, hc, tc_length_eventually hq hL hj, paperPatternWidth_blocks hq hL hj]
    with n hi hci hrn hb m h
  exact (hi hrn _ hci).mono hR hb.2.1.le h

end Hopkins
