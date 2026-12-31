import SignLaws.MasterNear
import Hopkins.ContourPattern

/-!
# The core at a general ratio

The core estimate for every fixed ratio below one and for every removed degree that is
at most linear in the number of rows. A core without added rows is used, and the degree
that the estimate removes is filled up to an even number.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology Real
open OPAC038.AllScale OPAC038.Reduction OPAC038.Tilt.Layout

variable [Palette]

/-- The rows of one degree at the ratio `γ`, with last part one. -/
def Rows (γ : ℝ) (n : ℕ) (row : List ℕ) : Prop :=
  Contour.Shift.Constructed pal γ n row ∧ Valid n row ∧ row.getLast? = some 1

/-- The row in degree `k+1` without its last part. -/
def core (γ : ℝ) (k : ℕ) : List ℕ := by
  classical
  exact if h : ∃ row, Rows γ (k+1) row then (Classical.choose h).dropLast else []

theorem core_ready {γ : ℝ} {k : ℕ} (h : ∃ row, Rows γ (k+1) row) :
    Contour.Shift.Constructed pal γ (k+1) (core γ k ++ [1]) ∧ Valid (k+1) (core γ k ++ [1]) := by
  obtain ⟨hc, hv, hl⟩ := Classical.choose_spec h
  obtain ⟨s, he⟩ := List.getLast?_eq_some_iff.mp hl
  rw [core, dif_pos h, he]
  rw [he] at hc hv
  simpa [List.dropLast_append] using And.intro hc hv

/-- The core has the smallest rows above every multiple of the scale; this is the common
bound for its parts. -/
theorem core_parts {γ : ℝ} {k : ℕ} (hr : Ready γ (pal*(k+1)))
    (h : ∃ row, Rows γ (k+1) row) : ∀ a ∈ core γ k, coreHeight γ (pal*(k+1)) ≤ a :=
  core_height_bound hr (core_ready h).1 (core_ready h).2

theorem core_valid {γ : ℝ} {k : ℕ} (h : ∃ row, Rows γ (k+1) row) : Valid k (core γ k) := by
  obtain ⟨hs,ho,hp⟩ := (core_ready h).2
  rw [List.sum_append, List.sum_singleton] at hs
  exact ⟨Nat.add_right_cancel hs, (List.pairwise_append.mp ho).1,
    fun a ha => hp a (List.mem_append_left [1] ha)⟩

theorem core_length_le {γ : ℝ} {k : ℕ} (h : ∃ row, Rows γ (k+1) row) :
    (core γ k).length ≤ k := by
  obtain ⟨hs,_,hp⟩ := core_valid h
  have : (core γ k).length • 1 ≤ (core γ k).sum :=
    List.card_nsmul_le_sum _ _ fun a ha => hp a ha
  rwa [hs,smul_eq_mul,mul_one] at this

/-- The removed degree is at most linear in the scale. -/
structure Plan (γ : ℝ) (n d : ℕ → ℕ) : Prop where
  pos : 0 < γ
  lt : γ < 1
  grow : Tendsto n atTop atTop
  deg : ∀ i, 1 ≤ d i
  small : ∃ C : ℝ, ∀ᶠ i in atTop, (d i:ℝ) ≤ C * goal γ (pal*n i)

/-- The degree of the row with the last part one. -/
def under (n d : ℕ → ℕ) (i : ℕ) : ℕ := n i - d i + 1

variable {γ : ℝ} {n d : ℕ → ℕ}

private theorem root_top : Tendsto (fun x : ℝ => √x) atTop atTop :=
  tendsto_atTop.mpr fun b => (eventually_ge_atTop (b^2)).mono fun _ h => le_sqrt_of_sq_le h

private def rt4 (n : ℕ → ℕ) (i : ℕ) : ℝ := √(√((pal*n i:ℕ):ℝ))

private theorem rt4_top (h : Plan γ n d) : Tendsto (rt4 n) atTop atTop :=
  (root_top).comp ((root_top).comp
    (tendsto_natCast_atTop_atTop.comp (pal_tendsto.comp h.grow)))

private theorem rt4_pow (i : ℕ) : rt4 n i ^ 4 = pal*n i := by
  have : rt4 n i ^ 4 = (rt4 n i ^ 2)^2 := by ring
  rw [this,rt4,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

private theorem small' (h : Plan γ n d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, (d i:ℝ) ≤ C * rt4 n i := by
  obtain ⟨C,hC⟩ := h.small
  refine ⟨|C|,abs_nonneg _,hC.mono fun i hi => hi.trans ?_⟩
  have g0 : 0 ≤ goal γ (pal*n i) := mul_nonneg (c_pos h.pos).le (Real.sqrt_nonneg _)
  have g1 : goal γ (pal*n i) ≤ rt4 n i := mul_le_of_le_one_left (Real.sqrt_nonneg _) (c_lt h.lt).le
  exact mul_le_mul (le_abs_self _) g1 g0 (abs_nonneg _)

theorem Plan.fraction (h : Plan γ n d) : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0) := by
  obtain ⟨C,C0,hC⟩ := small' h
  have top := rt4_top h
  have l : Tendsto (fun i => (C*pal)*(rt4 n i)⁻¹) atTop (𝓝 0) := by
    simpa using top.inv_tendsto_atTop.const_mul (C*pal)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [hC,top.eventually (eventually_ge_atTop 1),h.grow.eventually (eventually_gt_atTop 0)]
    with i a b e
  have np : (0:ℝ) < n i := Nat.cast_pos.mpr e
  have pp := pal_real
  have x0 : 0 < rt4 n i := by linarith
  rw [div_le_iff₀ np]
  refine a.trans ?_
  have q : (n i:ℝ) = rt4 n i^4/pal := by rw [rt4_pow]; field_simp
  rw [q]
  have : C*pal*(rt4 n i)⁻¹*(rt4 n i^4/pal) = C*rt4 n i*rt4 n i^2 := by field_simp; ring
  rw [this]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ b)

theorem Plan.half (h : Plan γ n d) : ∀ᶠ i in atTop, d i ≤ n i ∧ n i ≤ 2*under n d i ∧ 0 < n i := by
  filter_upwards [h.fraction.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    h.grow.eventually (eventually_gt_atTop 0)] with i a b
  have np : (0:ℝ) < n i := Nat.cast_pos.mpr b
  rw [div_lt_iff₀ np] at a
  have : 2*d i ≤ n i := by
    exact_mod_cast (by linarith : 2*(d i:ℝ) ≤ n i)
  unfold under
  omega

theorem Plan.ratio (h : Plan γ n d) : Tendsto (fun i => (under n d i:ℝ)/n i) atTop (𝓝 1) := by
  have a := (((tendsto_const_nhds (x := (1:ℝ))).sub h.fraction).add
    (tendsto_one_div_atTop_nhds_zero_nat.comp h.grow))
  simp only [sub_zero,add_zero] at a
  refine a.congr' ?_
  filter_upwards [h.half] with i b
  have np : (n i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply,under]
  rw [Nat.cast_add,Nat.cast_sub b.1]
  field_simp

theorem Plan.top (h : Plan γ n d) : Tendsto (under n d) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.half,h.grow.eventually (eventually_ge_atTop (2*b))] with i a e
  omega

theorem Plan.rows (h : Plan γ n d) : ∀ᶠ i in atTop, Ready γ (pal*under n d i) ∧
    ∃ row, Rows γ (under n d i) row :=
  h.top.eventually ((pal_tendsto.eventually (ready h.pos h.lt)).and
    (Contour.AllRatios.rows_exist pal_pos _ h.pos h.lt))

/-- The number of rows of the core. -/
def rank (γ : ℝ) (n d : ℕ → ℕ) (i : ℕ) : ℕ := (core γ (n i - d i)).length

theorem rank_ends {i : ℕ} (hr : Ready γ (pal*under n d i)) (hx : ∃ row, Rows γ (under n d i) row) :
    goal γ (pal*under n d i) ≤ rank γ n d i ∧
    (rank γ n d i:ℝ) ≤ (1 + 2*v (pal*under n d i)) * goal γ (pal*under n d i) ∧
    (rank γ n d i:ℝ) ≤ √(M (pal*under n d i)) ∧ N (pal*under n d i) ≤ rank γ n d i := by
  obtain ⟨_,t,hg,x,y,_,_,he,_⟩ := (core_ready (k := n i - d i) hx).1
  have e : rank γ n d i = N (pal*under n d i) + B (pal*under n d i) + t.sum := by
    have h' := congrArg OPAC038.WindowLaw.rank he
    rw [chain_rank] at h'
    simpa only [OPAC038.WindowLaw.rank,List.length_append,List.length_singleton,
      Nat.add_sub_cancel] using h'
  rw [e]
  exact ⟨(rank_bounds hr hg).1,(rank_bounds hr hg).2,upper_root hr hg,by omega⟩

theorem Plan.rank_ratio (h : Plan γ n d) :
    Tendsto (fun i => (rank γ n d i:ℝ)/goal γ (pal*n i)) atTop (𝓝 1) := by
  have hu : Tendsto (fun i => goal γ (pal*under n d i)/goal γ (pal*n i)) atTop (𝓝 1) := by
    have e (i : ℕ) : ((pal*under n d i:ℕ):ℝ)/((pal*n i:ℕ):ℝ) = (under n d i:ℝ)/n i := by
      push_cast; exact mul_div_mul_left _ _ pal_real.ne'
    have hd : Tendsto (fun i => ((pal*under n d i:ℕ):ℝ)/((pal*n i:ℕ):ℝ)) atTop (𝓝 1) := by
      simpa only [e] using h.ratio
    simpa only [goal,M,mul_div_mul_left _ _ (c_pos h.pos).ne',sqrt_one,
      sqrt_div (Nat.cast_nonneg _), sqrt_div (sqrt_nonneg _)] using hd.sqrt.sqrt
  have hu' : Tendsto (fun i => (1 + 2*v (pal*under n d i)) *
      (goal γ (pal*under n d i)/goal γ (pal*n i))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x := (1:ℝ))).add
        ((v_small.comp (pal_tendsto.comp h.top)).const_mul 2)).mul hu
  have g0 (i : ℕ) : 0 ≤ goal γ (pal*n i) := mul_nonneg (c_pos h.pos).le (sqrt_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hu' ?_ ?_
  · filter_upwards [h.rows] with i a
    exact div_le_div_of_nonneg_right (rank_ends a.1 a.2).1 (g0 i)
  · filter_upwards [h.rows] with i a
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (rank_ends a.1 a.2).2.1 (g0 i)

theorem Plan.goal_top (h : Plan γ n d) : Tendsto (fun i => goal γ (pal*n i)) atTop atTop :=
  (rt4_top h).const_mul_atTop (c_pos h.pos)

theorem Plan.rank_top (h : Plan γ n d) : Tendsto (rank γ n d) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (h.rank_ratio.pos_mul_atTop zero_lt_one h.goal_top).congr'
  filter_upwards [h.goal_top.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem Plan.scale (h : Plan γ n d) :
    Tendsto (fun i => (rank γ n d i:ℝ)^2/Hopkins.stretch Limit.alpha (n i)) atTop (𝓝 γ) := by
  have ht := (h.rank_ratio.pow 2).mul_const γ
  rw [one_pow, one_mul] at ht
  refine ht.congr fun i => ?_
  have he : goal γ (pal*n i) ^ 2 = γ * Hopkins.stretch Limit.alpha (n i) := by
    unfold goal c M Hopkins.stretch
    have a : OPAC038.Tilt.Saddle.alpha = Limit.alpha := rfl
    rw [a,mul_pow,Real.sq_sqrt (sqrt_nonneg _),Real.sq_sqrt (div_nonneg h.pos.le Limit.alpha_pos.le)]
    ring
  rw [div_pow,he,mul_comm γ,← div_div,div_mul_cancel₀ _ h.pos.ne']

/-- Half of the filled degree, and the filled degree. -/
def lift (d : ℕ) : ℕ := (d+5)/2
def full (d : ℕ) : ℕ := tailDegree 0 0 (lift d)

omit [Palette] in
theorem full_ends {d : ℕ} (h : 1 ≤ d) : d ≤ full d ∧ full d ≤ d+1 ∧ 3 ≤ lift d := by
  unfold full lift tailDegree; omega

theorem Plan.band (h : Plan γ n d) : ∀ᶠ i in atTop,
    full (d i) ≤ ⌊(√((pal*under n d i:ℕ):ℝ))^((17:ℝ)/20)⌋₊ := by
  obtain ⟨C,C0,hC⟩ := small' h
  have top := rt4_top h
  have pw := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/10)).comp top
  filter_upwards [hC,top.eventually (eventually_ge_atTop 1),h.half,
    pw.eventually (eventually_ge_atTop (2*C+2))] with i a b e p
  refine (full_ends (h.deg i)).2.1.trans (Nat.le_floor ?_)
  let x := rt4 n i
  have x1 : 1 ≤ x := b
  have x0 : 0 < x := by linarith
  change 2*C+2 ≤ x^((7:ℝ)/10) at p
  have low : x^2/2 ≤ √((pal*under n d i:ℕ):ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have q : x^4 = pal*n i := rt4_pow i
    have w : (n i:ℝ) ≤ 2*under n d i := by exact_mod_cast e.2.1
    have pp := pal_real
    have := mul_le_mul_of_nonneg_left w pp.le
    have y : (x^2/2)^2 = x^4/4 := by ring
    rw [y,q]
    push_cast
    have : (0:ℝ) ≤ pal*under n d i := by positivity
    linarith
  have two : (2:ℝ)^((17:ℝ)/20) ≤ 2 := by
    calc (2:ℝ)^((17:ℝ)/20) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have xx : (x^2)^((17:ℝ)/20) = x*x^((7:ℝ)/10) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul x0.le]
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add x0]
    norm_num
  calc ((d i+1:ℕ):ℝ) ≤ C*x+1 := by push_cast; linarith [a]
    _ ≤ x*(2*C+2)/2 := by nlinarith
    _ ≤ x*x^((7:ℝ)/10)/2 := by gcongr
    _ ≤ x*x^((7:ℝ)/10)/2^((17:ℝ)/20) := by gcongr
    _ = (x^2/2)^((17:ℝ)/20) := by rw [Real.div_rpow (by positivity) (by norm_num),xx]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) low (by norm_num)

/-- The columns for which the core estimate holds. -/
structure Good (n d : ℕ → ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  profile : ∀ i, Profile (n i) (f i)
  room : ∀ᶠ i in atTop, 2*d i ≤ f i 1
  usual : ∀ᶠ i in atTop, Palette.bad (n i - (d i-1)) (f i - onesProfile (d i-1)) = false

def rows (γ : ℝ) (n d : ℕ → ℕ) (i : ℕ) : Layout := ⟨core γ (n i - d i),0,0⟩

/-- The core estimate at every fixed ratio below one. -/
theorem core_test (h : Plan γ n d) {f : ℕ → ℕ → ℕ} (g : Good n d f)
    {ε η B D : ℝ} (hε : 0 < ε) (hη : 0 < η) (hB : 0 < B) :
    ∀ᶠ i in atTop, CoreTest (rows γ n d i) (lift (d i)) (n i)
      (pad (f i) (d i) (full (d i))) ε η B D := by
  let e := min ε (1/2)
  let a := min η e
  have he : 0 < e := lt_min hε (by norm_num)
  have ha : 0 < a := lt_min hη he
  let w (i : ℕ) : ℝ := tcBlockFloor (pal*under n d i)
  have wid : ∀ᶠ i in atTop, Tn (pal*under n d i)/48 ≤ w i/Real.log (rank γ n d i) ∧
      Tn (pal*under n d i)/48 ≤ w i^2/((rank γ n d i:ℝ)*Real.log (n i)) := by
    filter_upwards [h.rows,h.half,h.rank_top.eventually (eventually_gt_atTop 1)] with i x y z
    refine tc_pattern_width_growth x.1 (Nat.one_lt_cast.mpr z) ?_ ?_ (rank_ends x.1 x.2).2.2.1
    · exact (core_length_le (k := n i-d i) x.2).trans (Nat.sub_le _ _)
    · exact y.2.1.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ pal_pos))
  have tt : Tendsto (fun i => Tn (pal*under n d i)/48) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (T_large.comp (pal_tendsto.comp h.top)).atTop_mul_const (by norm_num)
  have cost := tc_pattern_costs_eventually h.rank_top h.grow
    (tendsto_atTop_mono' atTop (wid.mono fun _ h => h.1) tt)
    (tendsto_atTop_mono' atTop (wid.mono fun _ h => h.2) tt) (by norm_num : (0:ℝ) ≤ 2) B 36 D
  obtain ⟨C,hC⟩ := h.small
  have hv := (v_small.comp (pal_tendsto.comp h.top)).eventually_lt_const
    (by positivity : 0 < e/10)
  filter_upwards [cost (2*|C|+1),h.rows,h.half,h.band,hC,hv,g.room,g.usual,
    h.rank_ratio.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    h.goal_top.eventually (eventually_gt_atTop 0),h.rank_top.eventually (eventually_ge_atTop 1),
    h.top.eventually (Contour.AllRatios.colour_patterns pal_pos Palette.supply _ h.pos h.lt he ha)]
    with i co rd ha' lo sm hv' room us rr gp r1 pat
  let u := under n d i
  let A := rows γ n d i
  let K := full (d i)
  obtain ⟨k1,k2,k3⟩ := full_ends (h.deg i)
  have d1 := h.deg i
  have ud : n i - (d i-1) = u := by change _ = n i - d i + 1; omega
  let g' := f i - onesProfile (d i-1)
  have pg : Profile u g' := by
    rw [← ud]
    exact profile_sub_ones (g.profile i) (by omega)
  change Palette.bad (n i-(d i-1)) g' = false at us
  rw [ud] at us
  obtain ⟨con,val⟩ := core_ready (k := n i-d i) rd.2
  have ends := rank_ends rd.1 rd.2
  have fl : Contour.AllRatios.Floor γ (pal*u) (w i) := by
    intro t hg
    have all := tc_block_floor_all rd.1 hg
    exact ⟨all _ (List.mem_cons_self ..),all _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      fun b hb => all b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))⟩
  obtain ⟨P⟩ := pat (A.H ++ [1]) con g' pg us _ fl
  have len : OPAC038.WindowLaw.rank (A.H ++ [1]) = A.H.length := by
    simp [OPAC038.WindowLaw.rank]
  rw [len] at P
  have so : A.H.Pairwise (· ≥ ·) := (core_valid (k := n i-d i) rd.2).2.1
  have rel : ∀ k, 1 ≤ k → omitOnes (pad (f i) (d i) K) (tailDegree A.first A.second (lift (d i))) k =
      Contour.reduced g' k := by
    intro k hk
    change omitOnes (pad (f i) (d i) K) K k = _
    rw [omit_pad]
    by_cases e : k = 1
    · subst e
      simp only [omitOnes,Contour.reduced,if_true,g',Pi.sub_apply,onesProfile]
      omega
    · simp only [omitOnes,Contour.reduced,if_neg e,g',Pi.sub_apply,onesProfile,Nat.sub_zero]
  have N8 : (8:ℝ) ≤ N (pal*u) := by linarith only [rd.1.N_big,rd.1.tall]
  have u0 : 0 < u := Nat.succ_pos _
  have un : u ≤ n i := by change n i - d i + 1 ≤ n i; omega
  have test := pattern_of_contour A (lift (d i)) (n i) u (pad (f i) (d i) K) g' P so u0 un
    (fun k hk => pg.2.1 k hk) N8 (d1.trans k1) lo rel (by
      change K < pad (f i) (d i) K 1
      simp only [pad,if_true]; omega)
  have wp : 0 < w i := div_pos (Real.sqrt_pos.2 rd.1.mass)
    (mul_pos (by norm_num) (pow_pos rd.1.depth_pos _))
  refine (test.core k3 ha'.2.2 hB.le (by norm_num) wp.le N8 (Nat.cast_le.mpr ends.2.2.2) he
    (min_le_right _ _) (min_le_right _ _) ?_ ?_).weaken (min_le_left _ _) (min_le_left _ _)
  · apply (tc_block_floor_bound rd.1).trans
    change v (pal*u) < e/10 at hv'
    linarith only [mul_le_mul_of_nonneg_right hv'.le (Nat.cast_nonneg (α := ℝ) (N (pal*u)))]
  · refine co ((core_length_le (k := n i-d i) rd.2).trans (Nat.sub_le _ _)) K ?_
    have r1' : (1:ℝ) ≤ rank γ n d i := by exact_mod_cast r1
    rw [lt_div_iff₀ gp] at rr
    have k2' : (K:ℝ) ≤ d i + 1 := by exact_mod_cast k2
    have c1 : (d i:ℝ) ≤ |C| * goal γ (pal*n i) :=
      sm.trans (mul_le_mul_of_nonneg_right (le_abs_self _) gp.le)
    have c2 := mul_le_mul_of_nonneg_left rr.le (abs_nonneg C)
    linarith

end SignLaws.Master
