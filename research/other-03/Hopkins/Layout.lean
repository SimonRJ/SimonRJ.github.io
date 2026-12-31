import Hopkins.Transfer

/-!
# Integer lengths for the two prescribed ratios

The scale `r j n` is evaluated at the original degree. The core `H j k` is indexed
by its degree after deletion of the singleton, so the corresponding original
singleton construction has degree `k + 1`.
-/

namespace Hopkins

open Filter Topology OPAC038.Reduction

/-- The two floors of Section 17 with the remaining degree assigned to the core. -/
noncomputable def ratioLayout (r : ℕ → ℕ → ℝ) (H : ℕ → ℕ → List ℕ)
    (q L j n : ℕ) : Layout :=
  let t₁ := ⌊((q : ℝ) + 1 / (j : ℝ)) * r j n⌋₊
  let t₂ := ⌊(q : ℝ) * r j n⌋₊
  ⟨H j (n - tailDegree t₁ t₂ L), t₁, t₂⟩

/-- Growth, degree and height estimates for the core construction, before the
two ratios and the offset are chosen. Heights are bounded uniformly for
remaining degrees between half and all of the original degree. -/
def CoreInput (r : ℕ → ℕ → ℝ) (H : ℕ → ℕ → List ℕ) : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    Tendsto (r j) atTop atTop ∧
    Tendsto (fun n : ℕ => r j n / (n : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, Valid k (H j k)) ∧
    ∀ A : ℝ, ∀ᶠ n in atTop, ∀ k, n ≤ 2*k → k ≤ n →
      ∀ a ∈ H j k, A * r j n ≤ (a : ℝ)

/-- Once the gap in the unrounded lengths exceeds the offset, rounding leaves
enough room for both clusters. The same estimate bounds the largest part. -/
private theorem floor_bounds {q δ u : ℝ} {L : ℕ}
    (hq : 1 ≤ q) (hδ : 0 < δ) (hL : 3 ≤ L)
    (hu : (L : ℝ) ≤ u) (hgap : (L : ℝ) ≤ δ * u) :
    0 < ⌊q * u⌋₊ ∧ ⌊q * u⌋₊ + L ≤ ⌊(q + δ) * u⌋₊ ∧
      ((⌊(q + δ) * u⌋₊ + L : ℕ) : ℝ) ≤ (q + δ + 1) * u := by
  have hu1 : 1 ≤ u := (Nat.one_le_cast.mpr (by omega : 1 ≤ L)).trans hu
  have hu0 := zero_le_one.trans hu1
  have hq0 := zero_le_one.trans hq
  refine ⟨Nat.floor_pos.mpr (one_le_mul_of_one_le_of_one_le hq hu1), Nat.le_floor ?_, ?_⟩
  · rw [Nat.cast_add, add_mul]
    exact add_le_add (Nat.floor_le (mul_nonneg hq0 hu0)) hgap
  · rw [Nat.cast_add, add_mul (q + δ) 1 u, one_mul]
    exact add_le_add (Nat.floor_le (mul_nonneg (add_nonneg hq0 hδ.le) hu0)) hu

/-- Every fixed multiple of the scale is eventually below the degree. -/
private theorem scale_small {u : ℕ → ℝ}
    (hu : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 0)) (C : ℝ) :
    ∀ᶠ n in atTop, C * u n ≤ (n : ℝ) := by
  have h : Tendsto (fun n : ℕ => C * (u n / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hu.const_mul C
  filter_upwards [eventually_gt_atTop 0, h.eventually_lt_const zero_lt_one] with n hn he
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hn), one_mul] at he
  exact he.le

/-- The eight added parts occupy at most half the degree eventually. This
allows the uniform height bound and the eventual validity of the core to
apply at the remaining degree. -/
theorem ratioLayout_fits {r : ℕ → ℕ → ℝ} {H : ℕ → ℕ → List ℕ}
    (hc : CoreInput r H) (q : ℕ) (hq : 1 ≤ q) (L : ℕ) (hL : 3 ≤ L)
    (j : ℕ) (hj : 2 ≤ j) :
    ∀ᶠ n in atTop, (ratioLayout r H q L j n).Fits n L := by
  obtain ⟨hg, hs, hv, hh⟩ := hc j hj
  obtain ⟨K, hK⟩ := eventually_atTop.mp hv
  let δ : ℝ := 1 / (j : ℝ)
  have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  let A : ℝ := (q : ℝ) + δ + 1
  filter_upwards [hg.eventually (eventually_ge_atTop (L : ℝ)),
    (hg.const_mul_atTop hδ).eventually (eventually_ge_atTop (L : ℝ)),
    scale_small hs (16*A), eventually_ge_atTop (2*K), hh A] with n hu hgap hsmall hn hheight
  let t₁ := ⌊((q : ℝ) + δ) * r j n⌋₊
  let t₂ := ⌊(q : ℝ) * r j n⌋₊
  have hb : 0 < t₂ ∧ t₂ + L ≤ t₁ ∧ ((t₁ + L : ℕ) : ℝ) ≤ A * r j n :=
    floor_bounds (Nat.one_le_cast.mpr hq) hδ hL hu hgap
  obtain ⟨ht, hsep, htop⟩ := hb
  have hsize : 16 * (t₁ + L) ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_assoc] at hsmall
    exact (mul_le_mul_of_nonneg_left htop (by norm_num : (0 : ℝ) ≤ 16)).trans hsmall
  let d := tailDegree t₁ t₂ L
  have hd : 2*d ≤ n := by unfold d tailDegree; omega
  refine ⟨ht, show t₂ + L - 3 ≤ t₁ by omega, show d ≤ n by omega,
    hK (n-d) (by omega), ?_⟩
  intro a ha
  have ha' : t₁ + L ≤ a :=
    Nat.cast_le.mp (htop.trans (hheight (n-d) (by omega) (Nat.sub_le _ _) a ha))
  exact (Nat.sub_le _ 1).trans ha'

end Hopkins
