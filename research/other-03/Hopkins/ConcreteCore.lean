import Hopkins.Layout
import Hopkins.BlocksConstruction
import Hopkins.Palette

/-!
# The manuscript core in the two-ratio layout

The singleton construction is run at degree `k + 1`. Its last part is removed
to obtain a core of degree `k`. A common lower bound for the remaining parts
follows from the pre-rounding height estimate and the bound on every depth.
The floor defining each of the two new lengths still uses the original degree.
-/

namespace Hopkins
open Filter Topology Real OPAC038.AllScale OPAC038.Reduction OPAC038.Tilt.Layout

/-- The target rank at the original degree and parameter γ = 1 − 1/j. -/
noncomputable def paperScale [Palette] (j n : ℕ) := goal (1 - 1 / (j : ℝ)) (pal*n)

/-- The rows of degree `n` with last part one whose block sizes are taken from the
scale of `pal*n`. -/
def Built (j n : ℕ) [Palette] (row : List ℕ) : Prop :=
  Contour.Shift.Constructed pal (1 - 1 / (j : ℝ)) n row ∧ Valid n row ∧ row.getLast? = some 1

/-- Select the integer construction in degree `k + 1` and delete its singleton.
For the finitely many unprepared degrees at each `j ≥ 2`, use the empty list. -/
noncomputable def paperCore [Palette] (j k : ℕ) : List ℕ := by
  classical
  exact if h : ∃ row, Built j (k+1) row then (Classical.choose h).dropLast else []

private theorem gamma_bounds {j : ℕ} (hj : 2 ≤ j) :
    0 < 1 - 1 / (j : ℝ) ∧ 1 - 1 / (j : ℝ) < 1 := by
  have h : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hj' := zero_lt_one.trans h
  exact ⟨sub_pos.mpr ((div_lt_one hj').mpr h), sub_lt_self _ (one_div_pos.mpr hj')⟩

/-- Restoring the last cell recovers a valid row with all the specified
multiplicities and rounding conditions. -/
theorem paper_core_of_ready [Palette] {j k : ℕ} (h : ∃ row, Built j (k+1) row) :
    Contour.Shift.Constructed pal (1 - 1 / (j : ℝ)) (k+1) (paperCore j k ++ [1]) ∧
    Valid (k+1) (paperCore j k ++ [1]) := by
  obtain ⟨hc, hv, hl⟩ := Classical.choose_spec h
  obtain ⟨s, he⟩ := List.getLast?_eq_some_iff.mp hl
  rw [paperCore, dif_pos h, he]
  rw [he] at hc hv
  simpa [List.dropLast_append] using And.intro hc hv

theorem pal_tendsto [Palette] : Tendsto (fun n => pal*n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n pal_pos) tendsto_id

/-- In every large degree the scale is prepared and the row exists. -/
theorem prepared_rows [Palette] {j : ℕ} (hj : 2 ≤ j) :
    ∀ᶠ n in atTop, Ready (1 - 1 / (j : ℝ)) (pal*n) ∧ ∃ row, Built j n row := by
  obtain ⟨hp,hs⟩ := gamma_bounds hj
  exact (pal_tendsto.eventually (ready hp hs)).and
    (Contour.AllRatios.rows_exist pal_pos _ hp hs)

theorem paper_core_constructed [Palette] (j : ℕ) (hj : 2 ≤ j) :
    ∀ᶠ k in atTop, Contour.Shift.Constructed pal (1 - 1 / (j : ℝ)) (k+1) (paperCore j k ++ [1]) ∧
      Valid (k+1) (paperCore j k ++ [1]) :=
  ((tendsto_add_atTop_nat 1).eventually (prepared_rows hj)).mono fun _ h =>
    paper_core_of_ready h.2

/-- In the prepared range the construction determines the row uniquely,
so the use of choice in `paperCore` does not affect its value. -/
theorem paper_core_iff [Palette] {j k : ℕ} (h : Ready (1 - 1 / (j : ℝ)) (pal*(k+1)))
    (e : ∃ row, Built j (k+1) row) (s : List ℕ) :
    Contour.Shift.Constructed pal (1 - 1 / (j : ℝ)) (k+1) s ↔ s = paperCore j k ++ [1] := by
  have hc := (paper_core_of_ready e).1
  exact ⟨fun hs => Contour.Shift.Constructed.unique h hs hc, fun he => he.symm ▸ hc⟩

/-- The rank scale equals √(γ s) for s = √(pal n) / α. -/
theorem paper_scale_eq [Palette] (j n : ℕ) :
    paperScale j n = √((1 - 1 / (j : ℝ)) * (√((pal*n:ℕ):ℝ) / OPAC038.Limit.alpha)) := by
  unfold paperScale goal c M OPAC038.Tilt.Saddle.alpha OPAC038.Limit.alpha
  rw [← Real.sqrt_mul' _ (sqrt_nonneg _), div_mul_eq_mul_div, mul_div_assoc]

private theorem remove_one {k : ℕ} {s : List ℕ} (hv : Valid (k+1) (s ++ [1])) :
    Valid k s := by
  obtain ⟨hs,ho,hp⟩ := hv
  rw [List.sum_append, List.sum_singleton] at hs
  exact ⟨Nat.add_right_cancel hs, (List.pairwise_append.mp ho).1,
    fun a ha => hp a (List.mem_append_left [1] ha)⟩

variable {γ : ℝ} {n R b l L : ℕ} {t : List ℕ}

/-- Even the last depth is at most M^(−1/3). -/
theorem core_depth_bound (h : Ready γ n) (hl : 1 ≤ l) (hle : l ≤ L) :
    depth n L l ≤ (M n) ^ (-(1/3 : ℝ)) := by
  rw [depth, if_neg (by omega : l ≠ 0)]
  apply rpow_le_rpow_of_exponent_le (by linarith only [h.big])
  have h' : (l : ℝ) ≤ L := by exact_mod_cast hle
  have hq : (l:ℝ) / (3 * (L+1)) ≤ 1/3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith only [hq]

/-- Uniform height threshold after allowing a factor of two for rounding. -/
noncomputable def coreHeight (γ : ℝ) (n : ℕ) : ℝ :=
  slack γ * √(M n) / (2 * (M n) ^ (-(1/3 : ℝ)))

private theorem rounded_height (h : Ready γ n) (u : Allowed γ n R b)
    (hl : 1 ≤ l) (hle : l ≤ L) : coreHeight γ n ≤ H n L l R b := by
  have hp := h.mass
  have hd := depth_pos (L := L) h hl
  have hi := ideal_large h u hl hle
  have hr : ideal n L l R b ≤ 2 * (H n L l R b : ℝ) := by
    linarith only [hi, (abs_le.mp (rounded h u hl hle).2).1]
  have hprod := mul_le_mul hr
    (mul_le_mul (core_depth_bound h hl hle) (u.rank_le h) (Nat.cast_nonneg _)
      (by positivity)) (mul_nonneg hd.le (Nat.cast_nonneg _)) (by positivity)
  rw [coreHeight, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hp)
  rw [mul_assoc (slack γ), mul_self_sqrt hp.le]
  refine (height_bounds h u hl L).1.trans (hprod.trans_eq ?_)
  ring

private theorem later_heights (h : Ready γ n) (g : Chain γ n R t)
    (hw : N n ≤ R) (hl : 1 ≤ l) (hle : l + t.length ≤ L + 1) :
    ∀ a ∈ expand (blocks n L l R t), coreHeight γ n ≤ a := by
  induction g generalizing l with
  | stop => simp [blocks,expand]
  | more p s before _ ih =>
    rw [List.length_cons] at hle
    rw [blocks,expand]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [(List.mem_replicate.mp ha).2]
      exact rounded_height h (following h hw before) hl (by omega)
    · exact ih (by omega) (by omega : 1 ≤ l+1) (by omega) a ha

private theorem front_blocks {u b x y : ℕ} {s : List ℕ} {D : ℝ}
    (h : (List.replicate u x ++ (List.replicate b y ++ s)).Pairwise (· ≥ ·))
    (hb : 0 < b) (hy : D ≤ y) (hs : ∀ a ∈ s, D ≤ a) :
    ∀ a ∈ List.replicate u x ++ (List.replicate b y ++ s), D ≤ a := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · have hm : y ∈ List.replicate b y := List.mem_replicate.mpr ⟨hb.ne',rfl⟩
    exact hy.trans (Nat.cast_le.mpr
      ((List.pairwise_append.mp h).2.2 a ha y (List.mem_append_left s hm)))
  rcases List.mem_append.mp ha with ha | ha
  · rw [(List.mem_replicate.mp ha).2]; exact hy
  · exact hs a ha

/-- A finite lower bound for *every* retained part. It holds for any valid
row satisfying the construction predicate, independently of the choice of row. -/
theorem core_height_bound [Palette] {s : List ℕ} (h : Ready γ (pal*n))
    (hc : Contour.Shift.Constructed pal γ n (s ++ [1])) (hv : Valid n (s ++ [1])) :
    ∀ a ∈ s, coreHeight γ (pal*n) ≤ a := by
  obtain ⟨_,t,g,x,y,hy,_,he,_⟩ := hc
  unfold OPAC038.Fit.shape at he
  have he' := List.append_cancel_right he
  subst s
  have hf : coreHeight γ (pal*n) ≤ Hfirst (pal*n) t :=
    rounded_height h (initial_step h) le_rfl (by omega : 1 ≤ t.length+1)
  refine front_blocks (List.pairwise_append.mp hv.2.1).1 (initial_step h).pos
    (hf.trans (Nat.cast_le.mpr hy)) ?_
  exact later_heights h g (by omega) (by decide : 1 ≤ 2)
    (by omega : 2 + t.length ≤ t.length+1+1)

private theorem fourth_root_bound {n m : ℕ} (h : n ≤ 2 * m) :
    √(√(n:ℝ)) ≤ 2 * √(√(m:ℝ)) := by
  have h' : (n:ℝ) ≤ 2 * (m:ℝ) := by exact_mod_cast h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  linarith only [h', Nat.cast_nonneg (α := ℝ) m]

private theorem growth {m : ℕ → ℝ} {C K : ℝ} (hC : 0 < C) (hs : C < 1) (hK : 0 < K)
    (hm : Tendsto m atTop atTop) (he : ∀ n, m n ^ 2 = K*(n:ℝ)) :
    Tendsto (fun n => C * √(m n)) atTop atTop ∧
    Tendsto (fun n => (C * √(m n)) / (n:ℝ)) atTop (𝓝 0) := by
  constructor
  · apply Tendsto.const_mul_atTop hC
    apply tendsto_atTop.2
    intro b
    exact (hm.eventually (eventually_ge_atTop (b^2))).mono fun _ h => le_sqrt_of_sq_le h
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hm.inv_tendsto_atTop.const_mul K : Tendsto (fun n => K*(m n)⁻¹) atTop (𝓝 0)) ?_ ?_
    · exact Eventually.of_forall (fun n => by positivity)
    · filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
      have h : C * √(m n) ≤ m n :=
        (mul_le_of_le_one_left (sqrt_nonneg _) hs.le).trans
          (sqrt_le_iff.mpr ⟨zero_le_one.trans hn, le_self_pow₀ hn (by decide)⟩)
      apply (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)).trans
      have e : (n:ℝ) = m n ^ 2 / K := by rw [he n]; field_simp
      have m0 : 0 < m n := by linarith only [hn]
      rw [e]
      apply le_of_eq
      field_simp
      ring

private theorem eventual_height (hγ : 0 < γ) (hs : γ < 1) (A : ℝ) :
    ∀ᶠ n in atTop, 2 * |A| * √(M n) ≤ coreHeight γ n := by
  have hsmall : Tendsto (fun n => 4 * |A| * (M n) ^ (-(1/3 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp M_large).const_mul (4 * |A|)
  have hs' : 0 < slack γ := by unfold slack; linarith
  filter_upwards [ready hγ hs, hsmall.eventually_lt_const hs'] with n hn hbound
  have hp := hn.mass
  rw [coreHeight, le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hbound.le (Real.sqrt_nonneg (M n)) using 1
  ring

/-- The scale is sublinear, the remaining degrees are exact, and all parts
dominate each fixed multiple of the original scale uniformly for k ≥ n/2. -/
theorem paper_core [Palette] : CoreInput paperScale paperCore := by
  intro j hj
  obtain ⟨hp,hs⟩ := gamma_bounds hj
  obtain ⟨hg,hl⟩ := growth (c_pos hp) (c_lt hs) pal_real (M_large.comp pal_tendsto)
    (fun n => (M_sq _).trans (Nat.cast_mul _ _))
  refine ⟨hg,hl,(paper_core_constructed j hj).mono (fun _ h => remove_one h.2),?_⟩
  intro A
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((prepared_rows hj).and
    (pal_tendsto.eventually (eventual_height hp hs A)))
  filter_upwards [eventually_ge_atTop (2*K)] with n hn
  intro k hk _ a ha
  obtain ⟨⟨hr,hx⟩,hu⟩ := hK (k+1) (by omega)
  obtain ⟨hc,hv⟩ := paper_core_of_ready hx
  have hu' : paperScale j n ≤ 2 * √(M (pal*(k+1))) :=
    (mul_le_of_le_one_left (sqrt_nonneg _) (c_lt hs).le).trans
      (fourth_root_bound (by
        have := Nat.mul_le_mul_left pal (show n ≤ 2*(k+1) by omega)
        rwa [Nat.mul_left_comm] at this))
  have hpos : 0 ≤ paperScale j n := mul_nonneg (c_pos hp).le (sqrt_nonneg _)
  calc
    A * paperScale j n ≤ |A| * (2 * √(M (pal*(k+1)))) :=
      mul_le_mul (le_abs_self _) hu' hpos (abs_nonneg _)
    _ = 2 * |A| * √(M (pal*(k+1))) := by ring
    _ ≤ coreHeight _ _ := hu
    _ ≤ (a:ℝ) := core_height_bound hr hc hv a ha

/-- With the named core and scale the two prescribed clusters fit eventually. -/
theorem paper_layout_fits [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L) (j : ℕ) (hj : 2 ≤ j) :
    ∀ᶠ n in atTop, (ratioLayout paperScale paperCore q L j n).Fits n L :=
  ratioLayout_fits paper_core q hq L hL j hj

/-- Total degree of both clusters, with both floors evaluated at n. -/
noncomputable def paperTailDegree [Palette] (q L j n : ℕ) : ℕ :=
  let w := ratioLayout paperScale paperCore q L j n
  tailDegree w.first w.second L

/-- The eight added parts use a vanishing fraction of the degree. -/
theorem paper_tail_small [Palette] (q L j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => (paperTailDegree q L j n : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨hg,hs,_⟩ := paper_core j hj
  let C := 2 * ((q:ℝ) + 1 / (j:ℝ)) + 6 * q
  have hu : Tendsto (fun n => C * (paperScale j n / n) + (2 * (L:ℝ)) / n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hs.const_mul C).add (tendsto_natCast_atTop_atTop.const_div_atTop (2 * (L:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hg.eventually (eventually_ge_atTop 0)] with n hn
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  unfold paperTailDegree ratioLayout tailDegree
  dsimp only
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
  push_cast
  unfold C
  linarith only [Nat.floor_le (by positivity :
    0 ≤ ((q:ℝ) + 1 / (j:ℝ)) * paperScale j n),
    Nat.floor_le (by positivity : 0 ≤ (q:ℝ) * paperScale j n)]

/-- The degree before removing the singleton is asymptotic to the original degree. -/
theorem paper_layout_degree [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L) (j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => ((n - paperTailDegree q L j n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => 1 - (paperTailDegree q L j n : ℝ) / n + 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (paper_tail_small q L j hj)).add
      tendsto_one_div_atTop_nhds_zero_nat
  apply ht.congr'
  filter_upwards [paper_layout_fits q hq L hL j hj, eventually_gt_atTop 0] with n h hn
  have hd : paperTailDegree q L j n ≤ n := h.2.2.1
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hd, add_div, sub_div,
    div_self (Nat.cast_pos.mpr hn).ne']

private theorem core_rank_bounds [Palette] {γ : ℝ} {n : ℕ} {s : List ℕ}
    (h : Ready γ (pal*n)) (hc : Contour.Shift.Constructed pal γ n (s ++ [1])) :
    goal γ (pal*n) ≤ (s.length:ℝ) ∧ (s.length:ℝ) ≤ (1 + 2*v (pal*n)) * goal γ (pal*n) := by
  obtain ⟨_,t,hg,x,y,_,_,he,_⟩ := hc
  have hr : s.length = N (pal*n) + B (pal*n) + t.sum := by
    have h' := congrArg OPAC038.WindowLaw.rank he
    rw [chain_rank] at h'
    simpa only [OPAC038.WindowLaw.rank,List.length_append,List.length_singleton,
      Nat.add_sub_cancel] using h'
  rw [hr]
  exact rank_bounds h hg

/-- The actual number of retained parts is asymptotic to the rank scale
at the original degree. Both floors and the singleton correction are included. -/
theorem paper_layout_rank [Palette] (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L) (j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n =>
      ((ratioLayout paperScale paperCore q L j n).H.length : ℝ) / paperScale j n)
      atTop (𝓝 1) := by
  let m (n : ℕ) := n - paperTailDegree q L j n + 1
  have hdeg : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 1) :=
    paper_layout_degree q hq L hL j hj
  have hm : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hdeg.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne'
  obtain ⟨hp,hs⟩ := gamma_bounds hj
  have hu : Tendsto (fun n => paperScale j (m n) / paperScale j n) atTop (𝓝 1) := by
    have e (n : ℕ) : ((pal*m n:ℕ):ℝ)/((pal*n:ℕ):ℝ) = (m n:ℝ)/n := by
      push_cast; exact mul_div_mul_left _ _ pal_real.ne'
    have hd : Tendsto (fun n => ((pal*m n:ℕ):ℝ)/((pal*n:ℕ):ℝ)) atTop (𝓝 1) := by
      simpa only [e] using hdeg
    simpa only [paperScale,goal,M,mul_div_mul_left _ _ (c_pos hp).ne',sqrt_one,
      sqrt_div (Nat.cast_nonneg _), sqrt_div (sqrt_nonneg _)] using hd.sqrt.sqrt
  have hu' : Tendsto (fun n => (1 + 2*v (pal*m n)) * (paperScale j (m n) / paperScale j n))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x := (1:ℝ))).add ((v_small.comp (pal_tendsto.comp hm)).const_mul 2)).mul hu
  have hb : ∀ᶠ n in atTop,
      paperScale j (m n) ≤ ((ratioLayout paperScale paperCore q L j n).H.length : ℝ) ∧
      ((ratioLayout paperScale paperCore q L j n).H.length : ℝ) ≤
        (1 + 2*v (pal*m n)) * paperScale j (m n) := by
    filter_upwards [hm.eventually (prepared_rows hj)] with n hn
    exact core_rank_bounds hn.1 (paper_core_of_ready hn.2).1
  have hr (n : ℕ) : 0 ≤ paperScale j n := mul_nonneg (c_pos hp).le (sqrt_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hu'
    (hb.mono fun n hn => div_le_div_of_nonneg_right hn.1 (hr n)) ?_
  filter_upwards [hb] with n hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn.2 (hr n)

end Hopkins
