import Hopkins.Layout
import Hopkins.Height
import Hopkins.Balance

/-!
This file assembles a conditional result for the actual coefficient counts.
In particular, analytic inputs are explicit predicates, not declarations
of unproved facts. The signed expansion is required for every admitted
saddle pair and offset with nonzero product, of either strict sign.
-/
namespace Hopkins
open MeasureTheory Filter Topology Complex OPAC038 OPAC038.Singletons

theorem normalized_phase (z : ℂ) (h : ∀ k : ℕ, 0 < k → (z^k).im ≠ 0) :
    Nonresonant (z / (‖z‖ : ℂ)) := by
  have hz : z ≠ 0 := by
    intro he
    have hi := h 1 Nat.one_pos
    simp [he] at hi
  have hn := norm_ne_zero_iff.mpr hz
  constructor
  · rw [normSq_div, normSq_ofReal, normSq_eq_norm_sq, pow_two, div_self (mul_ne_zero hn hn)]
  · intro k hk
    rw [div_pow, ← ofReal_pow, div_ofReal_im]
    exact div_ne_zero (h k hk) (pow_ne_zero k hn)

variable {Ω : Type*} [MeasurableSpace Ω]
/-- Deterministic conditions that the random phase has to supply on a
full-measure set. D stands for the complex derivative and h for the real part
of the phase. The final condition is persistence after the two perturbations. -/
def CriticalData (P : ℕ → ℕ → Ω → ℝ → ℝ → Prop) (ω : Ω) : Prop :=
  ∃ (h : ℂ → ℝ) (D : ℂ → ℂ) (z : ℕ → ℂ) (w : ℂ) (C : ℝ),
    ContinuousOn h (Metric.closedBall 0 1) ∧ ‖w‖ = 1 ∧
    max (h 1) (h (-1)) < h w ∧
    (∀ᶠ q in atTop, ‖z q‖ < 1) ∧
    (∀ᶠ q in atTop, z q * D (z q) = (q : ℂ)) ∧
    (∀ᶠ q in atTop, ‖D (z q)‖^16 * (1 - ‖z q‖)^9 ≤ C) ∧
    (∀ᶠ q in atTop, ∃ a ∈ Set.Ioc (0 : ℝ) 1,
      saddleHeight h q ((a : ℂ)*w) ≤ saddleHeight h q (z q)) ∧
    (∀ᶠ q in atTop, (z q).im ≠ 0 →
      (∀ k : ℕ, 0 < k → ((z q)^k).im ≠ 0) ∧
      ∃ u v : ℕ → ℝ, Tendsto u atTop (𝓝 ((z q).re / ‖z q‖)) ∧
        Tendsto v atTop (𝓝 ((z q).re / ‖z q‖)) ∧ ∀ᶠ j in atTop, P q j ω (u j) (v j))

theorem saddle_of_critical {μ : Measure Ω} {P : ℕ → ℕ → Ω → ℝ → ℝ → Prop}
    (hm : ∀ q L j, MeasurableSet (Hit P q L j))
    (hc : ∀ᵐ ω ∂μ, CriticalData P ω) : SaddleInput μ P := by
  refine ⟨hm, ?_⟩
  filter_upwards [hc] with ω hω
  obtain ⟨h,D,z,w,C,hcont,hw,hgap,hdisk,hcrit,hder,hray,hpair⟩ := hω
  have hnr := eventual_nonreal_of_critical hcont hw hgap hdisk hcrit hder hray
  filter_upwards [hnr,hpair] with q hq hp
  obtain ⟨hk,u,v,hu,hv,hp'⟩ := hp hq
  refine ⟨_, normalized_phase (z q) hk, u, v, ?_, ?_, hp'⟩
  · rwa [div_ofReal_re]
  · rwa [div_ofReal_re]

/-- Exact real decomposition after taking the real parts of the 256 local
integrals. The normalization may incorporate the common positive factors.
These are obligations for Section 13, including the integral remainder. -/
def LocalExpansion (Y : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ (W : Finset ℕ × Finset ℕ → ℕ → ℝ) (R scale r : ℕ → ℝ),
    (∀ᶠ n in atTop, Y n = (∑ i ∈ twoSixAssignments, W i n) + R n) ∧
    Tendsto r atTop atTop ∧ (∀ᶠ n in atTop, 0 < scale n) ∧
    (∀ i ∈ twoSixAssignments, twoSixBalanced i →
      Tendsto (fun n => W i n * scale n * r n ^ 10) atTop (𝓝 p)) ∧
    (∀ i ∈ twoSixAssignments, ¬ twoSixBalanced i →
      ∃ C : ℝ, ∀ᶠ n in atTop, |W i n * scale n * r n ^ twoSixPower i| ≤ C) ∧
    Tendsto (fun n => R n * scale n * r n ^ 10) atTop (𝓝 0)

theorem local_negative {Y : ℕ → ℝ} {p : ℝ} (h : LocalExpansion Y p) (hp : p < 0) :
    ∀ᶠ n in atTop, Y n < 0 := by
  obtain ⟨W,R,scale,r,he,hr,hs,hmain,hrest,hR⟩ := h
  filter_upwards [he,two_six_sum_sign W R scale r p hp.ne hr hs hmain hrest hR] with n hn hw
  rw [hn]
  by_contra! hnon
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hnon hp.le)) hw

/-- The as-yet unproved local integral estimates for all convergent typical sequences. -/
def IntegralInput (s x : ℕ → ℝ) (row : ℕ → List ℕ) (typ : ℕ → (ℕ → ℕ) → Prop)
    (L : ℕ) (u v : ℝ) : Prop :=
  ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
    (∀ i, f i ∈ columns (m i)) → (∀ i, typ (m i) (f i)) →
    ProfileLimit s x m f →
    LocalExpansion (fun i => (Character.value (m i) (row (m i)) (f i) : ℝ))
      (chebU u (L-1) * chebCube v (L-3))

theorem sign_of_integral {s x : ℕ → ℝ} {row : ℕ → List ℕ} {typ : ℕ → (ℕ → ℕ) → Prop}
    {L : ℕ} {u v : ℝ} (h : IntegralInput s x row typ L u v)
    (hp : chebU u (L-1) * chebCube v (L-3) < 0) :
    SignInput s x row typ := by
  intro m hm f hf ht hlim
  filter_upwards [local_negative (h m hm f hf ht hlim) hp] with i hi
  exact_mod_cast hi

/-- The main *conditional* endpoint. No proof of the six hypotheses is
included in this declaration. The target uses the finite Frobenius integer
coefficient definition, not a numerical approximation to a character. -/
theorem limit_of_analytic_inputs {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : ℕ → ℕ → ℝ} {H : ℕ → ℕ → List ℕ} {s : ℕ → ℝ} {X : Ω → ℕ → ℝ}
    {Z : ℕ → Ω → ℕ → ℕ} {P : ℕ → ℕ → Ω → ℝ → ℝ → Prop}
    {T : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop}
    (hm : ∀ q L j, MeasurableSet (Hit P q L j))
    (hk : ∀ᵐ ω ∂μ, CriticalData P ω)
    (hs : SamplingInput μ s X Z)
    (hc : CoreInput r H)
    (ht : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2,
      Tendsto (fun n => μ.real {ω | ¬ T q L j n (Z n ω)}) atTop (𝓝 0))
    (hi : ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ᵐ ω ∂μ, ∀ u v, P q j ω u v →
        chebU u (L-1) * chebCube v (L-3) ≠ 0 →
        IntegralInput s (X ω) (fun n => (ratioLayout r H q L j n).row L)
          (T q L j) L u v) : Tendsto maxShare atTop (𝓝 1) := by
  refine limit_of_inputs (saddle_of_critical hm hk) hs (ratioLayout_fits hc) ht ?_
  intro q hq L hL j hj
  filter_upwards [hi q hq L hL j hj] with ω hint
  rintro ⟨u,v,hp,hneg⟩
  exact sign_of_integral (hint u v hp hneg.ne) hneg

end Hopkins
