import SignLaws.ColourGamma
import SignLaws.Rows

/-!
# Every share of signs for several colours

For every number of colours and every `a` with `0 < a < 1` there are rows of the symmetric
groups for which the share of the tuples with a negative entry tends to `a` and the share with
a positive entry tends to `1 - a`.
-/
noncomputable section
open Real Filter Topology MeasureTheory
namespace SignLaws.Colours
open OPAC038 Hopkins

section Palette
variable [Palette]

private theorem rows_high (rare : Rare) {a : ℝ} (h0 : 1/2 < a) (h1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ row, Reduction.Valid n row ∧
      a - ε < (num pal n (fun F => Character.value n row (tot F) < 0):ℝ)/Growth.coloured pal n ∧
      1 - a - ε < (num pal n (fun F => 0 < Character.value n row (tot F)):ℝ)/Growth.coloured pal n := by
  obtain ⟨q,hq,L,hL,j,hj,l1,l2⟩ := level_reached rare h0 h1 (show 0 < ε/3 by positivity)
  obtain ⟨b1,b2⟩ := abs_lt.mp l1
  have s1 := side_share rare true hq hL hj (b := a - ε) (by linarith)
  have s2 := side_share rare false hq hL hj (b := 1 - a - ε) (by linarith)
  filter_upwards [s1,s2,Hopkins.paper_layout_fits q hq L hL j hj] with n c1 c2 fit
  exact ⟨_,Hopkins.Layout.valid hL fit,by simpa only [Signed,if_true] using c1,
    by simpa only [Signed,Bool.false_eq_true,if_false] using c2⟩

private theorem rows_low (rare : Rare) {a : ℝ} (h0 : 0 < a) (h1 : a < 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ row, Reduction.Valid n row ∧
      a - ε < (num pal n (fun F => Character.value n row (tot F) < 0):ℝ)/Growth.coloured pal n ∧
      1 - a - ε < (num pal n (fun F => 0 < Character.value n row (tot F)):ℝ)/Growth.coloured pal n := by
  obtain ⟨γ,g0,g1,hg⟩ := gamma_exists h0 h1
  obtain ⟨e,he⟩ := block_rows g0 g1
  have s1 := block_share rare g0 g1 he true (b := a - ε) (by simpa using (hg ε hε).1)
  have s2 := block_share rare g0 g1 he false (b := 1 - a - ε) (by simpa using (hg ε hε).2)
  filter_upwards [s1,s2,he] with n c1 c2 fit
  exact ⟨_,fit.2.1,by simpa only [Marked,if_true] using c1,
    by simpa only [Marked,Bool.false_eq_true,if_false] using c2⟩

theorem rows_all (rare : Rare) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ row, Reduction.Valid n row ∧
      a - ε < (num pal n (fun F => Character.value n row (tot F) < 0):ℝ)/Growth.coloured pal n ∧
      1 - a - ε < (num pal n (fun F => 0 < Character.value n row (tot F)):ℝ)/Growth.coloured pal n := by
  rcases lt_trichotomy a (1/2) with h | h | h
  · exact rows_low rare h0 h ε hε
  · let δ := min (ε/2) (1/4)
    have d0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have d1 : δ ≤ ε/2 := min_le_left _ _
    have d2 : δ ≤ 1/4 := min_le_right _ _
    refine (rows_high rare (a:=a+δ) (by linarith) (by linarith) (ε/2) (by linarith)).mono ?_
    rintro n ⟨row,v,x,y⟩
    exact ⟨row,v,by linarith,by linarith⟩
  · exact rows_high rare h h1 ε hε

end Palette

/-- For every number `c` of colours. -/
theorem colour_rows {c : ℕ} (hc : 0 < c) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ row, Reduction.Valid n row ∧
      a - ε < (num c n (fun F => Character.value n row (tot F) < 0):ℝ)/Growth.coloured c n ∧
      1 - a - ε < (num c n (fun F => 0 < Character.value n row (tot F)):ℝ)/Growth.coloured c n :=
  @rows_all (palette c hc) (palette_rare c hc) a h0 h1 ε hε

end SignLaws.Colours
