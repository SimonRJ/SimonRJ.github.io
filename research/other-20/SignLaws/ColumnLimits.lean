import SignLaws.LongEven

/-!
# Two segments of limits of columns

For every `a` in `[0, 1/2]` some columns have the limit `(1 - a, 0, a)`, and for every `P` in
`[0, 1]` some columns have the limit `((1 - P)/2, P, (1 - P)/2)`.
-/
noncomputable section
open Finset Real Filter Topology Equiv
open scoped Classical Nat
namespace SignLaws
open Long

namespace Long

theorem sc_eq (n : ℕ) : √(6*n)/π = sc n := by
  unfold sc OPAC038.Limit.alpha
  rw [sqrt_mul (by norm_num),div_div_eq_mul_div,mul_comm]

theorem cycle_exists {n k : ℕ} (h2 : 2 ≤ k) (hn : k ≤ n) :
    ∃ g : Perm (Fin n), g.cycleType = {k} := by
  rw [Perm.exists_with_cycleType_iff]
  constructor
  · simpa using hn
  · intro a ha; rw [Multiset.mem_singleton.mp ha]; exact h2

theorem floor_near {x : ℝ} (hx : 0 ≤ x) : |2*(⌊x/2⌋₊:ℝ) - x| ≤ 2 := by
  have a := Nat.floor_le (show 0 ≤ x/2 by linarith)
  have b := Nat.lt_floor_add_one (x/2)
  rw [abs_le]; constructor <;> linarith

theorem odd_choice {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => ((2*⌊κ*sc n/2⌋₊+1:ℕ):ℝ)*(π/√(6*n))) atTop (𝓝 κ) := by
  have z : Tendsto (fun n => 3/sc n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop sc_top
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ z
  filter_upwards [sc_top.eventually_gt_atTop 0] with n h
  have f := abs_le.mp (floor_near (show 0 ≤ κ*sc n by positivity))
  have e : π/√(6*(n:ℝ)) = 1/sc n := by rw [← sc_eq,one_div_div]
  rw [Real.dist_eq,e,mul_one_div,div_sub' h.ne',abs_div,abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  push_cast
  rw [abs_le]; constructor <;> linarith [f.1,f.2]

theorem even_choice (b : ℝ) :
    Tendsto (fun n : ℕ => ((2*⌊sc n*(log (sc n)+log (log (sc n))+b)/2⌋₊:ℕ):ℝ)/(√(6*n)/π) -
      log (√(6*n)/π) - log (log (√(6*n)/π))) atTop (𝓝 b) := by
  have z : Tendsto (fun n => 2/sc n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop sc_top
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ?_ z
  filter_upwards [sc_top.eventually_gt_atTop 0,log_sc.eventually_ge_atTop (max 1 (-b))] with n h h1
  have l1 := le_trans (le_max_left _ _) h1
  have l2 := le_trans (le_max_right _ _) h1
  have l3 := log_nonneg l1
  have f := floor_near (show 0 ≤ sc n*(log (sc n)+log (log (sc n))+b) from
    mul_nonneg h.le (by linarith))
  rw [sc_eq,Real.dist_eq]
  push_cast
  have e : 2*(⌊sc n*(log (sc n)+log (log (sc n))+b)/2⌋₊:ℝ)/sc n - log (sc n) - log (log (sc n)) - b =
      (2*(⌊sc n*(log (sc n)+log (log (sc n))+b)/2⌋₊:ℝ) - sc n*(log (sc n)+log (log (sc n))+b))/sc n := by
    field_simp; ring
  rw [e,abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right f h.le

end Long

/-- **The first segment.** For every `a` between `0` and `1/2` and all large `n` there is a
column of the character table of the symmetric group on `n` letters whose share of negative entries is
close to `a`, whose share of positive entries is close to `1 - a`, and that has almost no zeros. -/
theorem column_segment (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ g : Perm (Fin n),
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ 0 < (χ g).re} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - (1-a)| < ε ∧
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ (χ g).re < 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - a| < ε ∧
      (Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ χ g = 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} < ε := by
  obtain ⟨c,c0,c1,ca⟩ : ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ |c-a| < ε/2 := by
    refine ⟨(1-min 1 ε/2)*a+min 1 ε/2*(1/4),?_,?_,?_⟩ <;>
    · have m1 := min_le_left 1 ε
      have m2 := min_le_right 1 ε
      have m0 : 0 < min 1 ε := lt_min one_pos hε
      generalize min 1 ε = m at *
      first
        | (rw [abs_lt]; constructor <;> nlinarith)
        | nlinarith
  have pos : 0 < 1-2*c := by linarith
  have hκ : 0 < -log (1-2*c) := neg_pos.mpr (log_neg pos (by linarith))
  have ch := odd_choice hκ
  have ch' : Tendsto (fun n : ℕ => rate n*((2*⌊-log (1-2*c)*sc n/2⌋₊+1:ℕ):ℝ)) atTop
      (𝓝 (-log (1-2*c))) := by
    refine ch.congr fun n => ?_
    rw [sc_rate,← sc_eq,one_div_div]; ring
  filter_upwards [odd_long_column hκ _ (fun n => odd_two_mul_add_one _) ch
      (show 0 < ε/2 by positivity),(sc_top.const_mul_atTop hκ).eventually_ge_atTop 2,
      near_window 1,near_le,log_sc.eventually_ge_atTop (-log (1-2*c)+1),
      sc_top.eventually_ge_atTop 1]
    with n h g2 g3 g4 g5 g6
  have fl := floor_near (show 0 ≤ -log (1-2*c)*sc n by linarith)
  have f1 : 1 ≤ ⌊-log (1-2*c)*sc n/2⌋₊ := Nat.one_le_floor_iff _ |>.mpr (by linarith)
  have le : 2*⌊-log (1-2*c)*sc n/2⌋₊+1 ≤ n := by
    have x := Nat.floor_le (show 0 ≤ -log (1-2*c)*sc n/2 by linarith)
    have : (2*⌊-log (1-2*c)*sc n/2⌋₊+1:ℝ) ≤ n := by
      push_cast at g3
      have : -log (1-2*c)*sc n ≤ sc n*log (sc n) := by nlinarith
      have : 0 ≤ sc n*log (sc n) := by nlinarith
      linarith
    exact_mod_cast this
  obtain ⟨g,hg⟩ := cycle_exists (by omega) le
  obtain ⟨a1,a2,a3⟩ := h g hg
  rw [neg_neg,exp_log pos] at a1 a2
  have a1 := abs_lt.mp a1
  have a2 := abs_lt.mp a2
  have ca := abs_lt.mp ca
  refine ⟨g,?_,?_,by linarith⟩ <;> rw [abs_lt] <;> constructor <;>
    linarith [a1.1,a1.2,a2.1,a2.2,ca.1,ca.2]

/-- **The second segment.** For every `P` between `0` and `1` and all large `n` there is a column of the
character table of the symmetric group on `n` letters whose share of zeros is close to `P` and
whose shares of positive and of negative entries are close to `(1 - P)/2`. -/
theorem column_zero_segment (P : ℝ) (h0 : 0 ≤ P) (h1 : P ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ g : Perm (Fin n),
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ 0 < (χ g).re} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - (1-P)/2| < ε ∧
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ (χ g).re < 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - (1-P)/2| < ε ∧
      |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ χ g = 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} - P| < ε := by
  obtain ⟨c,c0,c1,ca⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ |c-P| < ε/2 := by
    refine ⟨(1-min 1 ε/2)*P+min 1 ε/2*(1/2),?_,?_,?_⟩ <;>
    · have m1 := min_le_left 1 ε
      have m2 := min_le_right 1 ε
      have m0 : 0 < min 1 ε := lt_min one_pos hε
      generalize min 1 ε = m at *
      first
        | (rw [abs_lt]; constructor <;> nlinarith)
        | nlinarith
  have lp : 0 < -log c := neg_pos.mpr (log_neg c0 c1)
  set b := -log (-log c)
  have eb : exp (-exp (-b)) = c := by unfold b; rw [neg_neg,exp_log lp,neg_neg,exp_log c0]
  have ch := even_choice b
  have ch' : EvenScale (fun n => 2*⌊sc n*(log (sc n)+log (log (sc n))+b)/2⌋₊) b := by
    refine ch.congr fun n => ?_
    rw [sc_eq,sc_rate]; ring
  filter_upwards [even_long_column b _ (fun n => even_two_mul _) ch (show 0 < ε/2 by positivity),
    (k_top ch').eventually_ge_atTop 2,near_mult ch' 1,near_le] with n h g2 g3 g4
  have g2 : 2 ≤ 2*⌊sc n*(log (sc n)+log (log (sc n))+b)/2⌋₊ := by exact_mod_cast g2
  have le : 2*⌊sc n*(log (sc n)+log (log (sc n))+b)/2⌋₊ ≤ n := by
    have := g3.trans g4
    rw [one_mul] at this
    exact_mod_cast this
  obtain ⟨g,hg⟩ := cycle_exists g2 le
  obtain ⟨a1,a2,a3⟩ := h g hg
  rw [eb] at a1 a2 a3
  have a1 := abs_lt.mp a1
  have a2 := abs_lt.mp a2
  have a3 := abs_lt.mp a3
  have ca := abs_lt.mp ca
  refine ⟨g,?_,?_,?_⟩ <;> rw [abs_lt] <;> constructor <;>
    linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2,ca.1,ca.2]

end SignLaws
#print axioms SignLaws.column_segment
#print axioms SignLaws.column_zero_segment
