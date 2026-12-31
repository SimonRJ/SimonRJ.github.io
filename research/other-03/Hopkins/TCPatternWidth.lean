import Hopkins.ScaleLink

/-!
# A lower bound on every block width in the actual core

We use a real lower bound to avoid taking a minimum over a changing list.
It is computed at the degree of the row before deletion of the singleton.
-/
noncomputable section
namespace Hopkins
open Real Filter Topology OPAC038.AllScale

def tcBlockFloor (u : ℕ) : ℝ := √(M u) / (4 * Tn u ^ 6)

def patternDegree [Palette] (q L j n : ℕ) : ℕ := n - paperTailDegree q L j n + 1

def paperPatternWidth [Palette] (q L j n : ℕ) : ℝ := tcBlockFloor (pal*patternDegree q L j n)

variable {γ : ℝ} {u p : ℕ} {t : List ℕ}

theorem tc_block_floor_bound (h : Ready γ u) : tcBlockFloor u ≤ v u * N u / 2 := by
  have ht := h.depth_pos
  have hu := h.tall_pos
  rw [tcBlockFloor, le_div_iff₀ (by norm_num), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), v, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hu]
  have hx := mul_le_mul h.N_room h.small_log hu.le (by positivity)
  linarith only [hx]

private theorem tc_block_floor_later (h : Ready γ u) (hg : Chain γ u p t)
    (hp : N u ≤ p) : ∀ a ∈ t, tcBlockFloor u ≤ a := by
  induction hg with
  | stop => simp
  | more p t _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · apply (tc_block_floor_bound h).trans
      refine le_trans ?_ (Nat.le_ceil (v u * p))
      have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hp : (N u:ℝ) ≤ p) h.step_pos.le
      linarith only [h₁, enough h hp]
    · exact ih (by omega) a ha

theorem tc_block_floor_all (h : Ready γ u) (hg : Chain γ u (N u+B u) t) :
    ∀ a ∈ N u :: B u :: t, tcBlockFloor u ≤ a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · apply (tc_block_floor_bound h).trans
    linarith only [mul_le_mul_of_nonneg_right h.thin (Nat.cast_nonneg (α := ℝ) (N u)),
      Nat.cast_nonneg (α := ℝ) (N u)]
  rcases List.mem_cons.mp ha with rfl | ha
  · apply (tc_block_floor_bound h).trans
    linarith only [(B_bounds h).2.2, enough h le_rfl]
  exact tc_block_floor_later h hg (by omega) a ha

private theorem tc_pattern_root_bound (h : Ready γ u) : Tn u ^ 15 ≤ √(M u) := by
  apply le_sqrt_of_sq_le
  rw [← pow_mul, show 15 * 2 = 10 * 3 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h.mass_bound 3).trans_eq ?_
  rw [← rpow_mul_natCast h.mass.le, show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num, rpow_one]

theorem tc_pattern_width_growth (h : Ready γ u) {n r : ℕ} (hr : 1 < (r : ℝ))
    (hrn : r ≤ n) (hn : n ≤ 2 * u) (hr' : (r:ℝ) ≤ √(M u)) :
    Tn u / 48 ≤ tcBlockFloor u / Real.log r ∧
    Tn u / 48 ≤ tcBlockFloor u ^ 2 / ((r:ℝ) * Real.log n) := by
  have ht := h.depth_pos
  have ht' : 1 ≤ Tn u := by linarith only [h.depth]
  have hrn' : (r:ℝ) ≤ n := by exact_mod_cast hrn
  have hr₀ := zero_lt_one.trans hr
  have hn₀ := hr₀.trans_le hrn'
  have hlr := Real.log_pos hr
  have hln := Real.log_pos (hr.trans_le hrn')
  have hl : Real.log n ≤ 3 * Tn u := by
    refine (Real.log_le_log hn₀ (show (n:ℝ) ≤ 2*u by exact_mod_cast hn)).trans ?_
    have hu : 0 < (u:ℝ) := by rw [← M_sq]; exact pow_pos h.mass _
    rw [Real.log_mul (by norm_num) hu.ne', ← M_sq, Real.log_pow]
    norm_num
    change Real.log 2 + 2 * Tn u ≤ 3 * Tn u
    linarith only [ht', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hz := tc_pattern_root_bound h
  constructor
  · rw [le_div_iff₀ hlr]
    apply (mul_le_mul_of_nonneg_left ((Real.log_le_log hr₀ hrn').trans hl)
      (by positivity : 0 ≤ Tn u / 48)).trans
    rw [tcBlockFloor, le_div_iff₀ (by positivity)]
    linarith only [(pow_le_pow_right₀ ht' (by decide : 8 ≤ 15)).trans hz,
      pow_nonneg ht.le 8]
  · rw [le_div_iff₀ (mul_pos hr₀ hln)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul hr' hl hln.le (Real.sqrt_nonneg _))
      (by positivity : 0 ≤ Tn u / 48)).trans
    rw [tcBlockFloor, div_pow, le_div_iff₀ (by positivity)]
    have hh := (pow_le_pow_right₀ ht' (by decide : 14 ≤ 15)).trans hz
    linarith only [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg (M u))]

variable {q L j : ℕ}

theorem patternDegree_tendsto [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    Tendsto (patternDegree q L j) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine ((paper_layout_degree q hq L hL j hj).pos_mul_atTop zero_lt_one
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'

theorem paperPatternWidth_blocks [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    ∀ᶠ n in atTop,
      let u := pal*patternDegree q L j n
      Ready (1-1/(j:ℝ)) u ∧ 0 < paperPatternWidth q L j n ∧
      (paperRank q L j n:ℝ) ≤ √(M u) ∧
      ∃ t : List ℕ, Chain (1-1/(j:ℝ)) u (N u + B u) t ∧
        (∃ x y : ℕ, paperCore j (n - paperTailDegree q L j n) ++ [1] =
          OPAC038.Fit.shape (N u) (B u) x y (OPAC038.Tilt.Layout.expand (rest u t))) ∧
        ∀ a ∈ N u :: B u :: t, paperPatternWidth q L j n ≤ a := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hp := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  have hs : 1 - 1/(j:ℝ) < 1 := sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans hj'))
  filter_upwards [(patternDegree_tendsto hq hL hj).eventually (prepared_rows hj)] with n hn'
  let k := n - paperTailDegree q L j n
  let u := pal*patternDegree q L j n
  have hn : Ready (1-1/(j:ℝ)) u := hn'.1
  obtain ⟨_, t, hg, x, y, _, _, he, _⟩ := (paper_core_of_ready (k := k) hn'.2).1
  have hr : paperRank q L j n = N u + B u + t.sum := by
    have h' := congrArg OPAC038.WindowLaw.rank he
    rw [chain_rank] at h'
    simpa only [OPAC038.WindowLaw.rank, List.length_append, List.length_singleton,
      Nat.add_sub_cancel] using h'
  refine ⟨hn, ?_, hr ▸ upper_root hn hg, t, hg, ⟨x,y,he⟩, tc_block_floor_all hn hg⟩
  exact div_pos (Real.sqrt_pos.2 hn.mass) (mul_pos (by norm_num) (pow_pos hn.depth_pos _))

end Hopkins
