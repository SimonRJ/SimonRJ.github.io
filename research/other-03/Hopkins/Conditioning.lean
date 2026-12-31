import Hopkins.SmallTail
import Hopkins.Rectangles

/-!
# Conditioning by deletion of singleton parts

The original column needs at least `2*d` singletons. Testing the reduced
profile deletes only `d-1` of them. The weaker threshold is enough to count
all failures of that test by a bijection, even if they depend on the
number of remaining singletons.
-/

namespace Hopkins

open Filter Topology OPAC038 OPAC038.Singletons

/-- A profile consisting of `r` singleton parts. -/
def onesProfile (r k : ℕ) : ℕ := if k = 1 then r else 0

theorem onesProfile_le (r : ℕ) (f : ℕ → ℕ) :
    (∀ k, onesProfile r k ≤ f k) ↔ r ≤ f 1 := by
  constructor
  · intro h
    simpa only [onesProfile, if_true] using h 1
  · intro h k
    by_cases hk : k = 1
    · simpa only [onesProfile, hk, if_true] using h
    · simp [onesProfile, hk]

theorem weight_onesProfile {n : ℕ} (hn : 0 < n) (r : ℕ) : weight n (onesProfile r) = r := by
  have hs : ∀ k ∈ ({1} : Finset ℕ), k ≤ n := by simpa using hn
  have hout : ∀ k ∉ ({1} : Finset ℕ), onesProfile r k = 0 := by
    intro k hk
    exact if_neg (by simpa using hk)
  rw [weight_eq_sum_of_support hs hout]
  simp [onesProfile]

/-- Deleting any available number of singletons preserves the exact degree. -/
theorem profile_sub_ones {n r : ℕ} {f : ℕ → ℕ} (hf : Profile n f) (hr : r ≤ f 1) :
    Profile (n - r) (f - onesProfile r) := by
  have h := profile_after_deletion hf ((onesProfile_le r f).mpr hr)
  have he : n - weight n (onesProfile r) = n - r := by
    by_cases hn : 0 < n
    · rw [weight_onesProfile hn]
    · omega
  rwa [he] at h

def prepared [Palette] (bad : ℕ → (ℕ → ℕ) → Bool) (q L j n : ℕ) (f : ℕ → ℕ) : Prop :=
  let d := paperTailDegree q L j n
  2 * d ≤ f 1 ∧ bad (n - (d - 1)) (f - onesProfile (d - 1)) = false

theorem prepared_profile [Palette] {bad : ℕ → (ℕ → ℕ) → Bool} {q L j n : ℕ} {f : ℕ → ℕ}
    (hf : Profile n f) (hp : prepared bad q L j n f) :
    let d := paperTailDegree q L j n
    Profile (n - (d - 1)) (f - onesProfile (d - 1)) := by
  have h := hp.1
  exact profile_sub_ones hf (by omega)

private theorem mass_bool (n : ℕ) (b : (ℕ → ℕ) → Bool) :
    columnMass n (fun f => b f = true) = (((columns n).filter b).length : ℝ) / p n := by
  unfold columnMass
  congr 3
  apply List.filter_congr
  intro f _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

private theorem mass_nonneg (n : ℕ) (P : (ℕ → ℕ) → Prop) : 0 ≤ columnMass n P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem mass_mono (n : ℕ) {P Q : (ℕ → ℕ) → Prop} (h : ∀ f, P f → Q f) :
    columnMass n P ≤ columnMass n Q := by
  rw [← sub_nonneg, columnMass_sub n h]
  exact mass_nonneg _ _

private theorem mass_complement (n : ℕ) (P : (ℕ → ℕ) → Prop) :
    columnMass n (fun f => ¬ P f) = 1 - columnMass n P := by
  have huniv : columnMass n (fun _ => True) = 1 := by
    rw [columnMass_congr n (Q := fun _ => true = true) (by simp), mass_bool,
      List.filter_true]
    exact div_self (Nat.cast_ne_zero.mpr (p_pos n).ne')
  rw [← huniv, columnMass_sub n (fun _ _ => trivial)]
  exact columnMass_congr n (by simp)

/-- A failed test after deleting `r` singletons has mass at most its
fraction in degree `n-r`. The event includes availability of all `r` parts. -/
theorem deleted_bad_le {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (b : (ℕ → ℕ) → Bool) :
    columnMass n (fun f => r ≤ f 1 ∧ b (f - onesProfile r) = true) ≤
      columnMass (n - r) (fun g => b g = true) := by
  have hs : ∀ k, n < k → onesProfile r k = 0 := fun k hk => if_neg (by omega)
  have hw := weight_onesProfile hn r
  have he := deletion_count n (onesProfile r) rfl hs (hw.trans_le hr) b
  rw [hw] at he
  let B (f : ℕ → ℕ) := survives (onesProfile r) f && b (f - onesProfile r)
  have hB (f : ℕ → ℕ) : (r ≤ f 1 ∧ b (f - onesProfile r) = true) ↔ B f = true := by
    simp only [B, Bool.and_eq_true, survives_iff, onesProfile_le]
  rw [columnMass_congr n hB, mass_bool, mass_bool]
  unfold B
  rw [he]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (p_pos _))
    (Nat.cast_le.mpr (Moment.p_mono (Nat.sub_le _ _)))

/-- Exact two-term bound for the preparation failure, before taking limits. -/
theorem prepared_failure_le [Palette] (bad : ℕ → (ℕ → ℕ) → Bool) (q L j n : ℕ)
    (hn : 0 < n) (hd : 2 * paperTailDegree q L j n ≤ n) :
    let d := paperTailDegree q L j n
    columnMass n (fun f => ¬ prepared bad q L j n f) ≤
      1 - (p (n - 2 * d) : ℝ) / p n +
        columnMass (n - (d - 1)) (fun g => bad (n - (d - 1)) g = true) := by
  let d := paperTailDegree q L j n
  let A (f : ℕ → ℕ) := 2 * d ≤ f 1
  have hA : columnMass n A = (p (n - 2 * d) : ℝ) / p n := by
    have he (f : ℕ → ℕ) : A f ↔ atLeast (2 * d) f = true := by
      simp only [A, atLeast, decide_eq_true_eq]
    rw [columnMass_congr n he, mass_bool, atLeast_count n (2 * d) hn hd]
  have hsub : ∀ f, prepared bad q L j n f → A f := fun _ hp => hp.1
  dsimp only
  rw [mass_complement, ← hA, ← sub_add_sub_cancel 1 (columnMass n A)
    (columnMass n (prepared bad q L j n))]
  apply add_le_add_left
  rw [columnMass_sub n hsub]
  have hr : d - 1 ≤ n := by unfold d; omega
  refine (mass_mono n ?_).trans (deleted_bad_le hn hr (bad (n - (d - 1))))
  rintro f ⟨hf, hp⟩
  unfold A at hf
  exact ⟨by omega, Bool.eq_true_of_not_eq_false (fun h => hp ⟨hf, h⟩)⟩

/-- If the reduced failure fraction vanishes, the two conditions in
`prepared` hold simultaneously with probability tending to one. -/
theorem prepared_limit [Palette] {α : ℝ} (_hα : 0 < α) (hr : PartitionRatio α)
    (bad : ℕ → (ℕ → ℕ) → Bool)
    (hb : Tendsto (fun n => columnMass n (fun f => bad n f = true)) atTop (𝓝 0))
    (q L j : ℕ) (hj : 2 ≤ j) :
    Tendsto (fun n => columnMass n (fun f => ¬ prepared bad q L j n f)) atTop (𝓝 0) := by
  have ht := tail_sqrt_small q L j hj
  have hp := hr ht
  rw [mul_zero, neg_zero, Real.exp_zero] at hp
  have hu := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).add
    (hb.comp (tail_reduced_grows q L j hj))
  rw [sub_self, zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun n => mass_nonneg _ _)) ?_
  filter_upwards [(Limit.shift_growth ht).2.1, eventually_gt_atTop 0] with n hd hn
  exact prepared_failure_le bad q L j n hn hd.le

end Hopkins
