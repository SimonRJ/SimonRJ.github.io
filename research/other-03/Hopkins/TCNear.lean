import Hopkins.TCTail

/-! Pointwise comparison with the exact eight-dimensional integral at a good core node. -/
noncomputable section
namespace Hopkins
open MeasureTheory Filter

variable {g g' : ℂ → ℂ} {q q' u v : ℝ} {s s' : ℂ}
    {A : Layout} {L n : ℕ} {f : ℕ → ℕ} {a b C e P F H : ℝ}
    {z : Fin A.H.length → ℂˣ}
    {W : (Fin 8 → ℝ) → Fin 8 → ℂˣ} {K : (Fin 8 → ℝ) → ℂ}

def tcLoss (a b F H : ℝ) (d : ℕ) : ℝ :=
  tcCost a b F * (H + 1/d)

/-- The same disk and the same rule work for all central and near-exterior
core nodes. In the latter region the exponential absolute bound suffices. -/
theorem tc_near (hs : PeakWitness g q u s) (hs' : PeakWitness g' q' v s')
    (hL : 3 ≤ L) (hn : 0 < n) (hD : tailDegree A.first A.second L ≤ f 1)
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b^2 < 1) (hP : 0 < P) (hF : 0 ≤ F)
    (hd : 32 ≤ (A.H.length:ℝ)) (hfn : ∀ k, n < k → f k = 0)
    (hf : ∀ k, 1 ≤ k → (f k:ℝ) ≤ F*(A.H.length:ℝ)^2)
    (ht : TailTest A L f a C e P W K) (hz : TraceReady n f b H z) (J : ℂ) :
    let U := J * symCore A L n f z
    let V := J * symPeak hs hs' A L n f z
    let R := tcLoss a b F H A.H.length
    ‖V‖ ≤ P * (C * Real.exp R) * ‖U‖ ∧
      (R ≤ 1 → 16*R*C ≤ 1 → ‖V - ((e*P:ℝ):ℂ)*U‖ ≤ P/4 * ‖U‖) := by
  obtain ⟨c,hm,hy,hy',hV,hr,h₀⟩ := hz
  let y := scaled c⁻¹ z
  let d := A.H.length
  let D := tailDegree A.first A.second L
  let I := fun t => K t * tcIdeal A L f (W t)
  let T := fun t => (d:ℂ)^D * (K t * tcFull A L n f y (W t))
  let R := tcLoss a b F H d
  have hi : Integrable T (cubeMeasure 7) :=
    (tcFull_integrable A L n f y ht.moments).const_mul _
  have hc := tcCost_nonneg ha hb hF
  have hH : 0 ≤ H := (tcVariance_nonneg _).trans hV
  have hnR : 0 ≤ R := mul_nonneg hc (by positivity)
  have he : ∀ᵐ t ∂cubeMeasure 7, ∃ E : ℂ, T t = I t * Complex.exp E ∧ ‖E‖ ≤ R := by
    filter_upwards [ht.disk] with t htw
    obtain ⟨E,he,hE⟩ := tc_series ha hb hab hF hd hfn hf hy hy' (tc_scaled_center hm) htw hr
    refine ⟨E,?_,hE.trans (mul_le_mul_of_nonneg_left (add_le_add hV le_rfl) hc)⟩
    unfold T I tcFull tcIdeal
    rw [mul_assoc (tailAverage _ _ _ _),he]
    unfold d D
    ring
  have hT := tc_integral_error ht.integrable hi ht.absolute ht.signed hP hnR he
  let x := J * symCore A L n f z
  have heq : J * symPeak hs hs' A L n f z = (∫ t, T t ∂cubeMeasure 7) * x := by
    rw [symPeak_flexible hs hs' A L n hL hn f z c hD hm h₀ ht.moments]
    unfold T
    rw [integral_const_mul]
    unfold d D x y
    ring
  change ‖J * symPeak hs hs' A L n f z‖ ≤ P*(C*Real.exp R)*‖x‖ ∧
    (R ≤ 1 → 16*R*C ≤ 1 → ‖J * symPeak hs hs' A L n f z - ((e*P:ℝ):ℂ)*x‖ ≤ P/4*‖x‖)
  rw [heq, norm_mul _ x, ← sub_mul, norm_mul _ x]
  exact ⟨mul_le_mul_of_nonneg_right (hT.1.trans_eq (mul_comm _ _)) (norm_nonneg _),
    fun h₁ h₂ => mul_le_mul_of_nonneg_right (hT.2 h₁ h₂) (norm_nonneg _)⟩

end Hopkins
