import Hopkins.Update
import Hopkins.Resample
import Hopkins.SimpleAt
import Hopkins.SimpleCount

/-!
# Moving any one nonconstant coefficient and comparing critical roots

Resampling input k changes the phase by a real multiple of z^k. We use
the unnormalised direction z^k, so the coefficient of this perturbation
is the difference of the two exponential inputs divided by k.
-/

namespace Hopkins
open Filter Topology Set
open scoped ComplexConjugate

variable {ω : ℕ → ℝ}

theorem bounded_update_at [Palette] (h : BoundedX ω) (k : ℕ) (u : ℝ) :
    BoundedX (swapX ω k u) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨max C ‖movedX ω k u / k‖,?_⟩
  intro i
  by_cases hi : i = k
  · subst i
    simp [swap_self]
  · simpa only [swap_other ω hi] using
      (hC i).trans (le_max_left C ‖movedX ω k u / k‖)

theorem phase_update_at [Palette] (h : BoundedX ω) {k : ℕ} (hk : 0 < k) (u : ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    limitPhase (exponentialX (swapX ω k u)) 1 z =
    limitPhase (exponentialX ω) 1 z + (((movedX ω k u - exponentialX ω k) / k : ℝ) : ℂ) * z^k := by
  obtain ⟨C,hC⟩ := h
  let a := limitCoeff (exponentialX ω) 1
  have hs : Summable (fun i => (a i : ℂ) * z ^ i) := by
    apply ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left (|C| + 1)).of_norm_bounded
    intro i
    rw [norm_mul, Complex.norm_real, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) i)
    by_cases hi : i = 0
    · simp [a,limitCoeff,hi]; positivity
    rw [show a i = exponentialX ω i / i - 1 / i by simp [a,limitCoeff,hi,sub_div]]
    apply (norm_sub_le _ _).trans
    apply add_le_add ((hC i).trans (le_abs_self C))
    have hp := Nat.one_le_cast (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hi)
    rw [Real.norm_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le zero_lt_one hp |>.trans (by simp)
  let d := (((movedX ω k u - exponentialX ω k) / k : ℝ) : ℂ) * z^k
  have hsum := hs.hasSum.add (hasSum_ite_eq k d)
  apply Eq.trans _ hsum.tsum_eq
  apply tsum_congr
  intro i
  by_cases hi : i = k
  · subst i
    simp [a,d,limitCoeff,swap_self,hk.ne']
    ring
  · simp [a,hi,limitCoeff,swap_other ω hi]

theorem phase_update_germ [Palette] (h : BoundedX ω) {k : ℕ} (hk : 0 < k) (u : ℝ)
    {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) 1) :
    limitPhase (exponentialX (swapX ω k u)) 1 =ᶠ[𝓝 z]
      (fun w => limitPhase (exponentialX ω) 1 w +
        (((movedX ω k u - exponentialX ω k) / k : ℝ) : ℂ) * w^k) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact phase_update_at h hk u (by simpa using hw)

theorem countable_coefficient_preimage [Palette] {S : Set ℝ} (hs : S.Countable) (ω : ℕ → ℝ)
    {k : ℕ} (hk : 0 < k) :
    {u : ℝ | u ∈ Ioc (0:ℝ) 1 ∧ (movedX ω k u - exponentialX ω k) / k ∈ S}.Countable := by
  apply Set.Countable.mono _
    (countable_moved_preimage ω k (hs.image (fun a => a * k + exponentialX ω k)))
  rintro u ⟨hu,he⟩
  refine ⟨hu, (movedX ω k u - exponentialX ω k) / k, he, ?_⟩
  simp only [div_mul_cancel₀ _ (Nat.cast_ne_zero (R := ℝ) |>.mpr hk.ne'), sub_add_cancel]

theorem SimpleAt.transfer {g h : ℂ → ℂ} {q : ℕ} {z : ℂ} (ha : SimpleAt g q z)
    (he : g =ᶠ[𝓝 z] h) : SimpleAt h q z := by
  have hm : (fun w => w * deriv g w) =ᶠ[𝓝 z] (fun w => w * deriv h w) :=
    (EventuallyEq.rfl (f := fun w => w)).mul he.deriv
  exact ⟨by rw [← he.deriv_eq]; exact ha.1, by rw [← hm.deriv_eq]; exact ha.2⟩

theorem simpleAt_of_ne {g : ℂ → ℂ} {q : ℕ} {z : ℂ} (hg : AnalyticAt ℂ g z)
    (hq : 0 < q) (he : z * deriv g z = (q : ℂ))
    (hne : z^2 * deriv (deriv g) z + (q : ℂ) ≠ 0) : SimpleAt g q z :=
  ⟨he, fun h => hne ((multiple_critical_iff hg hq he).mp h)⟩

/-- Agreement of the first two real moments determines an unordered conjugate pair. -/
theorem conjugate_of_two_powers {z w : ℂ} (h1 : (z^1).re = (w^1).re)
    (h2 : (z^2).re = (w^2).re) : w = z ∨ w = conj z := by
  simp only [pow_one] at h1
  simp only [pow_two,Complex.mul_re,h1] at h2
  have he : w.im^2 = z.im^2 := by nlinarith only [h2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact Or.inl (Complex.ext h1.symm h)
  · exact Or.inr (Complex.ext (by rw [Complex.conj_re,h1]) (by rw [Complex.conj_im,h]))

end Hopkins
