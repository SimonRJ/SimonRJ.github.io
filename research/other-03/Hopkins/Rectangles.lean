import Hopkins.Deletion
import Hopkins.PartitionRatio

/-!
# Finite-dimensional laws of the multiplicities

The probability here is the fraction of columns in a finite list. Thresholds
are rounded upwards before deletion, so lower endpoints are included, even
when a threshold is attained exactly. Subtraction gives half-open boxes.
-/

noncomputable section
namespace Hopkins

open Filter Topology Real OPAC038 OPAC038.Singletons

/-- The moving ratio of partition numbers at the square-root scale. -/
def PartitionRatio (α : ℝ) : Prop :=
  ∀ {j : ℕ → ℕ} {x : ℝ}, Tendsto (fun n => (j n : ℝ) / √n) atTop (𝓝 x) →
    Tendsto (fun n => (p (n - j n) : ℝ) / p n) atTop (𝓝 (exp (-(α * x))))

/-- The normalized multiplicity at index `k`. -/
def normalized (α : ℝ) (n : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℝ :=
  (f k : ℝ) / (√(n : ℝ) / α)

/-- The fraction of columns satisfying an arbitrary predicate. -/
def columnMass (n : ℕ) (P : (ℕ → ℕ) → Prop) : ℝ := by
  classical
  exact (((columns n).filter fun f => decide (P f)).length : ℝ) / p n

open MeasureTheory in
theorem uniform_columnMass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → ℕ → ℕ} (hu : UniformColumn μ n Z)
    (P : (ℕ → ℕ) → Prop) : μ.real {ω | P (Z ω)} = columnMass n P := by
  classical
  simpa only [columnMass, decide_eq_true_eq] using uniform_count hu (fun f => decide (P f))

theorem columnMass_congr (n : ℕ) {P Q : (ℕ → ℕ) → Prop}
    (h : ∀ f, P f ↔ Q f) : columnMass n P = columnMass n Q := by
  rw [show P = Q from funext fun f => propext (h f)]

/-- Subtract a nested event before taking any limit. -/
theorem columnMass_sub (n : ℕ) {P Q : (ℕ → ℕ) → Prop} (h : ∀ f, Q f → P f) :
    columnMass n P - columnMass n Q = columnMass n (fun f => P f ∧ ¬ Q f) := by
  classical
  have hlen (l : List (ℕ → ℕ)) :
      (l.filter fun f => decide (P f)).length =
        (l.filter fun f => decide (P f ∧ ¬ Q f)).length +
        (l.filter fun f => decide (Q f)).length := by
    induction l with
    | nil => rfl
    | cons f l ih =>
      by_cases hq : Q f
      · simp [hq, h f hq, ih, Nat.add_assoc]
      · by_cases hp : P f <;> simp [hp, hq, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  unfold columnMass
  rw [hlen, Nat.cast_add, add_div, add_sub_cancel_right]
  simp

/-- The recursive weight can also be summed over any finite support. -/
theorem weight_eq_sum_of_support {S : Finset ℕ} {n : ℕ} {h : ℕ → ℕ}
    (hs : ∀ k ∈ S, k ≤ n) (hh : ∀ k ∉ S, h k = 0) :
    weight n h = ∑ k ∈ S, k * h k := by
  have he (m : ℕ) : weight m h = ∑ k ∈ Finset.range (m + 1), k * h k := by
    induction m with
    | zero => simp [weight, total]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl
  rw [he]
  exact (Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs k hk)))
    (fun k _ hk => by rw [hh k hk, mul_zero])).symm

variable {α : ℝ}

/-- Rounding the multiplicity threshold changes the scaled shift by at
most the reciprocal of the square root, also when the threshold is zero. -/
theorem scaled_ceil_limit (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (⌈x * (√(n : ℝ) / α)⌉₊ : ℝ) / √n) atTop (𝓝 (x / α)) := by
  have hbase : Tendsto (fun n : ℕ => x * (√(n : ℝ) / α) / √n) atTop (𝓝 (x / α)) := by
    apply (tendsto_const_nhds (x := x / α)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ (by positivity)]
  have hinc := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Limit.grow_sqrt
  have hupper := hbase.add hinc
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase hupper ?_ ?_
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)
  · filter_upwards with n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le (by positivity)

/-- Total degree removed to reach all lower endpoints simultaneously. -/
def boxShift (α : ℝ) (S : Finset ℕ) (a : ℕ → ℝ) (n : ℕ) : ℕ :=
  ∑ k ∈ S, k * ⌈a k * (√(n : ℝ) / α)⌉₊

theorem boxShift_limit (hα : 0 < α) {S : Finset ℕ} {a : ℕ → ℝ}
    (ha : ∀ k ∈ S, 0 ≤ a k) :
    Tendsto (fun n => (boxShift α S a n : ℝ) / √n) atTop
      (𝓝 ((∑ k ∈ S, (k : ℝ) * a k) / α)) := by
  simp only [boxShift, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul,
    mul_assoc]
  apply tendsto_finset_sum
  intro k hk
  simpa only [div_eq_mul_inv] using (scaled_ceil_limit hα (ha k hk)).const_mul (k : ℝ)

/-- Exact probability at a finite degree large enough for the deletion.
The condition on the shift prevents truncated subtraction past zero. -/
theorem joint_survival_eq (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {S : Finset ℕ} (hS : ∀ k ∈ S, 0 < k) (hs : ∀ k ∈ S, k ≤ n)
    {a : ℕ → ℝ} (hw : boxShift α S a n ≤ n) :
    columnMass n (fun f => ∀ k ∈ S, a k ≤ normalized α n f k) =
      (p (n - boxShift α S a n) : ℝ) / p n := by
  classical
  let h (k : ℕ) := if k ∈ S then ⌈a k * (√(n : ℝ) / α)⌉₊ else 0
  have out (k : ℕ) (hk : k ∉ S) : h k = 0 := if_neg hk
  have hin (k : ℕ) (hk : k ∈ S) : h k = ⌈a k * (√(n : ℝ) / α)⌉₊ := if_pos hk
  have he : weight n h = boxShift α S a n := by
    rw [weight_eq_sum_of_support hs out]
    exact Finset.sum_congr rfl fun k hk => by rw [hin k hk]
  have h0 := out 0 (fun hk => (lt_irrefl 0) (hS 0 hk))
  have hs' (k : ℕ) (hk : n < k) : h k = 0 := out k fun h' => not_le_of_gt hk (hs k h')
  have hp : 0 < √(n : ℝ) / α := by positivity
  have iff (f : ℕ → ℕ) : (∀ k ∈ S, a k ≤ normalized α n f k) ↔
      ∀ k, h k ≤ f k := by
    constructor
    · intro hf k
      by_cases hk : k ∈ S
      · rw [hin k hk, Nat.ceil_le]
        exact (le_div_iff₀ hp).mp (hf k hk)
      · rw [out k hk]
        exact Nat.zero_le _
    · intro hf k hk
      apply (le_div_iff₀ hp).mpr
      rw [← Nat.ceil_le, ← hin k hk]
      exact hf k
  rw [← he, ← survival_count n h h0 hs' (he.trans_le hw)]
  unfold columnMass
  congr 3
  apply List.filter_congr
  intro f _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, survives_iff]
  exact iff f

/-- The joint survival function of any finite collection of positive indices
converges to that of independent exponentials with respective rates `k`. -/
theorem joint_survival_limit (hα : 0 < α) (hr : PartitionRatio α)
    {S : Finset ℕ} (hS : ∀ k ∈ S, 0 < k) {a : ℕ → ℝ} (ha : ∀ k ∈ S, 0 ≤ a k) :
    Tendsto (fun n => columnMass n (fun f => ∀ k ∈ S, a k ≤ normalized α n f k))
      atTop (𝓝 (exp (-(∑ k ∈ S, (k : ℝ) * a k)))) := by
  have ht := boxShift_limit hα ha
  have hl := hr ht
  rw [mul_div_cancel₀ _ hα.ne'] at hl
  have hs : ∀ᶠ n : ℕ in atTop, ∀ k ∈ S, k ≤ n :=
    (eventually_all_finset S).mpr fun k _ => eventually_ge_atTop k
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0, hs, (Limit.shift_growth ht).2.1] with n hn hn' hw
  exact (joint_survival_eq hα hn hS hn' hw.le).symm

/-- Simultaneous convergence for half-open boxes on `S` and lower bounds on
a disjoint set `U`. At each step a single interval is expressed as a
difference of two lower rays, with every other constraint held fixed. -/
theorem joint_mixed_limit (hα : 0 < α) (hr : PartitionRatio α)
    {S U : Finset ℕ} (hS : ∀ k ∈ S, 0 < k) (hU : ∀ k ∈ U, 0 < k)
    (hd : Disjoint S U) {a b c : ℕ → ℝ}
    (ha : ∀ k ∈ S, 0 ≤ a k) (hab : ∀ k ∈ S, a k ≤ b k) (hc : ∀ k ∈ U, 0 ≤ c k) :
    Tendsto (fun n => columnMass n (fun f =>
      (∀ k ∈ S, a k ≤ normalized α n f k ∧ normalized α n f k < b k) ∧
      ∀ k ∈ U, c k ≤ normalized α n f k)) atTop
      (𝓝 ((∏ k ∈ S, (exp (-(k * a k)) - exp (-(k * b k)))) *
        ∏ k ∈ U, exp (-(k * c k)))) := by
  induction S using Finset.induction_on generalizing U c with
  | empty =>
    simpa [← Finset.sum_neg_distrib, Real.exp_sum] using joint_survival_limit hα hr hU hc
  | @insert i S hi ih =>
    rw [Finset.forall_mem_insert] at hS ha hab
    obtain ⟨hiU, hd⟩ := Finset.disjoint_insert_left.mp hd
    have hd' : Disjoint S (insert i U) := Finset.disjoint_insert_right.mpr ⟨hi, hd⟩
    have hu : ∀ k ∈ insert i U, 0 < k := (Finset.forall_mem_insert _ _ _).mpr ⟨hS.1, hU⟩
    let E (t : ℝ) (n : ℕ) (f : ℕ → ℕ) :=
      (∀ k ∈ S, a k ≤ normalized α n f k ∧ normalized α n f k < b k) ∧
      t ≤ normalized α n f i ∧ ∀ k ∈ U, c k ≤ normalized α n f k
    have ht (t : ℝ) (hp : 0 ≤ t) :
        Tendsto (fun n => columnMass n (E t n)) atTop
          (𝓝 ((∏ k ∈ S, (exp (-(k * a k)) - exp (-(k * b k)))) *
            (exp (-(i * t)) * ∏ k ∈ U, exp (-(k * c k))))) := by
      let d := Function.update c i t
      have hdi : d i = t := Function.update_self i t c
      have hdu (k : ℕ) (hk : k ∈ U) : d k = c k :=
        Function.update_of_ne (fun hki : k = i => hiU (hki ▸ hk)) t c
      have hd0 : ∀ k ∈ insert i U, 0 ≤ d k := by
        rw [Finset.forall_mem_insert, hdi]
        exact ⟨hp, fun k hk => (hdu k hk).symm ▸ hc k hk⟩
      have hprod : (∏ k ∈ U, exp (-(k * d k))) = ∏ k ∈ U, exp (-(k * c k)) :=
        Finset.prod_congr rfl fun k hk => by rw [hdu k hk]
      have hl := ih hS.2 hu hd' ha.2 hab.2 hd0
      rw [Finset.prod_insert hiU, hdi, hprod] at hl
      apply hl.congr
      intro n
      apply columnMass_congr
      intro f
      rw [Finset.forall_mem_insert, hdi]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      exact forall_congr' fun k => forall_congr' fun hk => by rw [hdu k hk]
    have hl := (ht (a i) ha.1).sub (ht (b i) (ha.1.trans hab.1))
    rw [Finset.prod_insert hi, sub_mul, sub_mul, mul_assoc, mul_assoc,
      mul_left_comm (exp _), mul_left_comm (exp _)]
    apply hl.congr
    intro n
    rw [columnMass_sub n (fun f h => ⟨h.1, hab.1.trans h.2.1, h.2.2⟩)]
    apply columnMass_congr
    intro f
    simp only [E, Finset.forall_mem_insert]
    constructor
    · rintro ⟨⟨hbox, hlo, hu'⟩, hnot⟩
      exact ⟨⟨⟨hlo, lt_of_not_ge fun h => hnot ⟨hbox, h, hu'⟩⟩, hbox⟩, hu'⟩
    · rintro ⟨⟨⟨hlo, hhi⟩, hbox⟩, hu'⟩
      exact ⟨⟨hbox, hlo, hu'⟩, fun h => (not_le_of_gt hhi) h.2.1⟩

/-- Joint convergence on half-open coordinate boxes, directly as fractions
of the verified column enumeration. -/
theorem joint_box_limit (hα : 0 < α) (hr : PartitionRatio α)
    {S : Finset ℕ} (hS : ∀ k ∈ S, 0 < k) {a b : ℕ → ℝ}
    (ha : ∀ k ∈ S, 0 ≤ a k) (hab : ∀ k ∈ S, a k ≤ b k) :
    Tendsto (fun n => columnMass n (fun f =>
      ∀ k ∈ S, a k ≤ normalized α n f k ∧ normalized α n f k < b k)) atTop
      (𝓝 (∏ k ∈ S, (exp (-(k * a k)) - exp (-(k * b k))))) := by
  simpa using joint_mixed_limit hα hr hS (U := ∅) (by simp) (by simp) ha hab (c := a) (by simp)

end Hopkins
