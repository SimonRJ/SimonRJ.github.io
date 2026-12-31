import Hopkins.TCCore
import Hopkins.ScaleLower

/-! # Passing from two independent estimates to the actual extremum

All rank, multiplicity, disk and scale constants are eliminated here.
Neither estimate asks for the sign of an actual character.
-/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory OPAC038 OPAC038.Singletons

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

def tcTarget [Palette] (q L j n : ℕ) (f : ℕ → ℕ) (z w : ℂ) : ℝ :=
  leadingScale q L j n f z w * |(columnMultiplier f q L j n z w).re|

theorem tc_target_lower [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hl : ProfileLimit (stretch Limit.alpha) x m f)
    (h : MovingSignData x q L j u v m f a b z w d) :
    ∃ D > 0, ∀ᶠ i in atTop, Real.exp (-D * paperRank q L j (m i)) ≤
      tcTarget q L j (m i) (f i) (z i) (w i) := by
  obtain ⟨X,hX,hx⟩ := leadingScale_lower hq hL hj hm hl h
  have hd := abs_pos.mpr h.ne_zero
  have ht : Tendsto (fun i => |(columnMultiplier (f i) q L j (m i) (z i) (w i)).re|)
      atTop (𝓝 |d|) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp h.limit).abs
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  have he : Tendsto (fun i => Real.exp (-(paperRank q L j (m i):ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp hr)
  refine ⟨X+1,by positivity,?_⟩
  filter_upwards [hx,ht.eventually_const_lt (show |d|/2 < |d| by linarith),
    he.eventually_lt_const (show (0:ℝ) < |d|/2 by linarith)] with i hi hbi hei
  rw [show -(X+1)*(paperRank q L j (m i):ℝ) =
    -X*paperRank q L j (m i) + -(paperRank q L j (m i):ℝ) by ring,
    Real.exp_add,tcTarget]
  exact mul_le_mul hi (hei.le.trans hbi.le) (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans hi)

theorem tc_column_cap [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hl : ProfileLimit (stretch Limit.alpha) x m f) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ i in atTop, ∀ k, 1 ≤ k →
      (f i k:ℝ) ≤ F*(paperRank q L j (m i):ℝ)^2 := by
  have hj' : (1:ℝ) < j := Nat.one_lt_cast.mpr hj
  have hγ : 0 < 1 - 1 / (j:ℝ) := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hj')).mpr hj')
  obtain ⟨B,_,hh⟩ := phase_coefficient_bound
    (r := fun i => (paperRank q L j (m i):ℝ)) hl hγ
    ((paper_layout_scale q hq L hL j hj).comp hm.tendsto_atTop)
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  refine ⟨|B|+1,by positivity,?_⟩
  filter_upwards [hh,hr.eventually (eventually_gt_atTop 0)] with i hi hri k hk
  have hi' := hi k
  rw [columnCoeff,if_neg (show k ≠ 0 by omega),Real.norm_eq_abs] at hi'
  have hk' : 1/(k:ℝ) ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (Nat.one_le_cast.mpr hk : (1:ℝ) ≤ k)).trans_eq (div_one _)
  have hri' : 0 < (paperRank q L j (m i):ℝ) := Nat.cast_pos.mpr hri
  apply (div_le_iff₀ (pow_pos hri' 2)).mp
  linarith only [(abs_le.mp hi').2,le_abs_self B,hk']

theorem tc_parts_weight (n : ℕ) (f : ℕ → ℕ) :
    (∑ k ∈ Finset.range n, f (k+1)) ≤ weight n f := by
  unfold weight
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Finset.sum_range_succ,total]
    exact Nat.add_le_add ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem tc_list_length (l : List ℕ) (h : ∀ t ∈ l, 0 < t) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [List.length_cons,List.sum_cons]
    omega

theorem tc_length_eventually [Palette] (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    ∀ᶠ n in atTop, paperRank q L j n ≤ n := by
  filter_upwards [paper_layout_fits q hq L hL j hj] with n hi
  have hv := hi.2.2.2.1
  exact (tc_list_length _ hv.2.2).trans (hv.1.le.trans (Nat.sub_le _ _))

theorem tc_disk_slack {ρ : ℝ} (hρ : ρ < 1) : ∃ b : ℝ, 1 < b ∧ ρ*b^2 < 1 := by
  have ht : Tendsto (fun b : ℝ => ρ*b^2) (𝓝[>] 1) (𝓝 (ρ*1^2)) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousWithinAt)
  have he : ∀ᶠ b in 𝓝[>] (1:ℝ), 1 < b := self_mem_nhdsWithin
  exact (he.and (ht.eventually_lt_const (show ρ*1^2 < (1:ℝ) by simpa using hρ))).exists

end Hopkins
