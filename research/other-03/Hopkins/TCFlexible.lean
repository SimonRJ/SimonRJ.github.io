import Hopkins.CenteredIntegral

/-!
# The centred tail on arbitrary exact Laurent rules

The centred expression is Laurent in the eight tail nodes with complex
coefficients. Two rules agreeing on every monomial therefore give equal
integrals. This also proves integrability before division by any overall
core factor. The connection back to the full character is restricted to
the region of nonvanishing active traces.
-/
noncomputable section
namespace Hopkins
open MeasureTheory OPAC038 OPAC038.FrobeniusPoly Finset

def tcFull (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (y : Fin A.H.length → ℂˣ) (w : Fin 8 → ℂˣ) :=
  tailAverage A.first A.second L w * traceCorrection n f y w * crossProduct y w

private abbrev TailFun := (Fin 8 → ℂˣ) → ℂ

private inductive LaurentEight : TailFun → Prop where
  | constant (c : ℂ) : LaurentEight (fun _ => c)
  | mono (u : E 7) : LaurentEight (fun w => laurentMon (r:=7) w u)
  | add {F G : TailFun} : LaurentEight F → LaurentEight G → LaurentEight (fun w => F w + G w)
  | mul {F G : TailFun} : LaurentEight F → LaurentEight G → LaurentEight (fun w => F w * G w)

private theorem LaurentEight.sub {F G : TailFun} (hf : LaurentEight F) (hg : LaurentEight G) :
    LaurentEight (fun w => F w - G w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((LaurentEight.constant (-1)).mul hg)

private theorem LaurentEight.pow {F : TailFun} (hf : LaurentEight F) (n : ℕ) :
    LaurentEight (fun w => F w ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .constant _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

private theorem LaurentEight.sum {ι : Type*} (s : Finset ι) {F : ι → TailFun}
    (h : ∀ i ∈ s, LaurentEight (F i)) : LaurentEight (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .constant _
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [sum_insert hi]
    exact h.1.add (ih h.2)

private theorem LaurentEight.prod {ι : Type*} (s : Finset ι) {F : ι → TailFun}
    (h : ∀ i ∈ s, LaurentEight (F i)) : LaurentEight (fun w => ∏ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .constant _
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [prod_insert hi]
    exact h.1.mul (ih h.2)

private theorem LaurentEight.zpower (i : Fin 8) (u : ℤ) :
    LaurentEight (fun w => (w i : ℂ)^u) := by
  let e : E 7 := fun j => if j = i then u else 0
  have he : (fun w : Fin 8 → ℂˣ => (w i:ℂ)^u) = fun w => laurentMon (r:=7) w e := by
    funext w
    rw [laurentMon,prod_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e,hj]
    · simp
  rw [he]
  exact .mono e

private theorem LaurentEight.node (i : Fin 8) :
    LaurentEight (fun w => (w i : ℂ)) := by
  simpa only [zpow_one] using LaurentEight.zpower i 1

private theorem LaurentEight.tail_piece (H : List ℕ) (π : Equiv.Perm (Fin 8)) :
    LaurentEight (fun w => targetProduct H (w ∘ π) * weylProduct (w ∘ π)) := by
  apply LaurentEight.mul
  · unfold targetProduct
    exact LaurentEight.prod _ (fun i _ => LaurentEight.zpower (π i) _)
  · unfold weylProduct
    apply LaurentEight.prod
    intro j hj
    apply LaurentEight.prod
    intro i hi
    have hj' := mem_range.mp hj
    have hi' := (mem_range.mp hi).trans hj'
    simp only [coord,dif_pos hj',dif_pos hi',Function.comp_apply,div_eq_mul_inv]
    apply (LaurentEight.constant 1).sub
    apply (LaurentEight.node _).mul
    simpa only [zpow_neg_one] using LaurentEight.zpower (π ⟨i,hi'⟩) (-1)

private theorem tcFull_laurent (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (y : Fin A.H.length → ℂˣ) :
    LaurentEight (tcFull A L n f y) := by
  unfold tcFull
  apply LaurentEight.mul
  · apply LaurentEight.mul
    · unfold tailAverage
      apply (LaurentEight.constant _).mul
      exact LaurentEight.sum _ (fun σ _ => LaurentEight.tail_piece _ (clusterPerm σ))
    · unfold traceCorrection
      apply LaurentEight.prod
      intro k _
      apply LaurentEight.pow
      apply (LaurentEight.constant 1).add
      simp only [div_eq_mul_inv]
      apply LaurentEight.mul _ (LaurentEight.constant _)
      unfold tracePower
      exact LaurentEight.sum _ (fun i _ => (LaurentEight.node i).pow _)
  · unfold crossProduct
    apply LaurentEight.prod
    intro i _
    apply LaurentEight.prod
    intro j _
    simp only [div_eq_mul_inv]
    exact (LaurentEight.constant _).sub ((LaurentEight.node i).mul (LaurentEight.constant _))

variable {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
    {μ : Measure Ω} {ν : Measure Υ} {W : Ω → Fin 8 → ℂˣ} {K : Ω → ℂ}
    {W' : Υ → Fin 8 → ℂˣ} {K' : Υ → ℂ}

private def JointMoments (μ : Measure Ω) (W : Ω → Fin 8 → ℂˣ) (K : Ω → ℂ)
    (ν : Measure Υ) (W' : Υ → Fin 8 → ℂˣ) (K' : Υ → ℂ) : Prop :=
  ∀ u : E 7,
    Integrable (fun t => K t * laurentMon (r:=7) (W t) u) μ ∧
    Integrable (fun t => K' t * laurentMon (r:=7) (W' t) u) ν ∧
    (∫ t, K t * laurentMon (r:=7) (W t) u ∂μ) =
      ∫ t, K' t * laurentMon (r:=7) (W' t) u ∂ν

private theorem LaurentEight.preserve {F : TailFun} (hf : LaurentEight F)
    (hh : JointMoments μ W K ν W' K') :
    JointMoments μ W (fun t => K t * F (W t)) ν W' (fun t => K' t * F (W' t)) := by
  induction hf generalizing K K' with
  | constant c =>
    intro u
    obtain ⟨h₁,h₂,he⟩ := hh u
    simp only [mul_right_comm _ c,integral_mul_const,he]
    exact ⟨h₁.mul_const c,h₂.mul_const c,trivial⟩
  | mono v =>
    intro u
    simp only [mul_assoc,← laurentMon_add]
    exact hh (v+u)
  | add hf hg ih₁ ih₂ =>
    intro u
    obtain ⟨h₁,h₂,he⟩ := ih₁ hh u
    obtain ⟨h₃,h₄,he'⟩ := ih₂ hh u
    simp only [mul_add,add_mul]
    exact ⟨h₁.add h₃,h₂.add h₄,(integral_add h₁ h₃).trans
      ((congrArg₂ (· + ·) he he').trans (integral_add h₂ h₄).symm)⟩
  | mul hf hg ih₁ ih₂ =>
    simp only [← mul_assoc]
    exact ih₂ (ih₁ hh)

theorem tcFull_exact (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (y : Fin A.H.length → ℂˣ)
    (hw : MonomialMoments μ W K) (hw' : MonomialMoments ν W' K') :
    Integrable (fun t => K t * tcFull A L n f y (W t)) μ ∧
    Integrable (fun t => K' t * tcFull A L n f y (W' t)) ν ∧
    (∫ t, K t * tcFull A L n f y (W t) ∂μ) =
      ∫ t, K' t * tcFull A L n f y (W' t) ∂ν := by
  have hh : JointMoments μ W K ν W' K' :=
    fun u => ⟨hw.integrable u,hw'.integrable u,(hw.integral u).trans (hw'.integral u).symm⟩
  simpa [laurentMon] using (tcFull_laurent A L n f y).preserve hh 0

theorem tcFull_integrable (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (y : Fin A.H.length → ℂˣ)
    (hw : MonomialMoments μ W K) :
    Integrable (fun t => K t * tcFull A L n f y (W t)) μ :=
  (tcFull_exact A L n f y hw hw).1

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}

theorem symPeak_flexible (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hL : 3 ≤ L) (hn : 0 < n) (f : ℕ → ℕ)
    (z : Fin A.H.length → ℂˣ) (c : ℂˣ)
    (hD : tailDegree A.first A.second L ≤ f 1)
    (hm : tracePower z 1 = (A.H.length : ℂ) * (c : ℂ))
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0)
    (hw : MonomialMoments μ W K) :
    symPeak ha hb A L n f z = symCore A L n f z *
      (A.H.length : ℂ) ^ tailDegree A.first A.second L *
      ∫ t, K t * tcFull A L n f (scaled c⁻¹ z) (W t) ∂μ := by
  have h0 := peak_contour_moments ha hb (fun _ => 1)
  simp only [one_mul] at h0
  rw [symPeak_centered ha hb A L n hL hn f z c hD hm h]
  exact congrArg (_ * ·) (tcFull_exact A L n f (scaled c⁻¹ z) h0 hw).2.2

end Hopkins
