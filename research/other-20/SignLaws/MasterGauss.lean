import SignLaws.MasterLocal

/-!
# The Gaussian integral of a balanced cell

Half of the nodes sit at a saddle and half at the conjugate saddle, in any order. The
limit density factors over the two halves and its integral is a positive number. The
Schur factor at such nodes is a Gegenbauer value.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology PowerSeries
open scoped ComplexConjugate

variable {m N : ℕ}

/-- Half of the values are `true`. -/
def Even (m : ℕ) (σ : Fin (2*m) → Bool) : Prop := (univ.filter fun j => σ j = true).card = m

theorem even_exists (m : ℕ) : ∃ σ, Even m σ := by
  refine ⟨fun j => decide (j.val < m),?_⟩
  simp only [Even,decide_eq_true_eq]
  have : (univ.filter fun j : Fin (2*m) => j.val < m) = (univ : Finset (Fin m)).map
      (Fin.castLEEmb (by omega : m ≤ 2*m)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨j.val,h⟩,rfl⟩
    · rintro ⟨i,rfl⟩; exact i.isLt
  rw [this,card_map,card_univ,Fintype.card_fin]

theorem Even.split {σ : Fin (2*m) → Bool} (h : Even m σ) :
    ∃ E : Fin m ⊕ Fin m ≃ Fin (2*m), (∀ i, σ (E (.inl i)) = true) ∧ ∀ i, σ (E (.inr i)) = false := by
  have c1 : Fintype.card {j // σ j = true} = m := by rw [Fintype.card_subtype]; exact h
  have c2 : Fintype.card {j // ¬ σ j = true} = m := by
    rw [Fintype.card_subtype_compl,c1,Fintype.card_fin]; omega
  let A := (Fintype.equivFinOfCardEq c1).symm
  let B := (Fintype.equivFinOfCardEq c2).symm
  refine ⟨(Equiv.sumCongr A B).trans (Equiv.sumCompl _),fun i => ?_,fun i => ?_⟩
  · simpa using (A i).2
  · simpa using (B i).2

/-! ### Products over pairs -/

theorem pairs_ordered {M : Type*} [CommMonoid M] (H : Fin N → Fin N → M) :
    ∏ p ∈ gaussianPairs N, H p.1 p.2 * H p.2 p.1 = ∏ i, ∏ j, if i ≠ j then H i j else 1 := by
  have e : (∏ i, ∏ j, if i ≠ j then H i j else 1) =
      ∏ p : Fin N × Fin N, (if p.1 < p.2 then H p.1 p.2 else 1) * (if p.2 < p.1 then H p.1 p.2 else 1) := by
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h,h.ne,h.not_lt]
    · simp [h]
    · simp [h,h.ne',h.not_lt]
  rw [e,prod_mul_distrib,prod_mul_distrib,gaussianPairs,prod_filter,prod_filter]
  congr 1
  exact Fintype.prod_equiv (Equiv.prodComm _ _) _ _ (fun p => rfl)

/-- The factor of an ordered pair. -/
def pairPart (α : ℂ) (κ : ℝ) (s t : Bool) (x y : ℝ) : ℂ :=
  if s = t then (if s then α else conj α) * (|x-y|:ℝ) else (κ:ℂ)

/-- The limit density of a cell, without the Schur factor. -/
def mixed (β α : ℂ) (κ : ℝ) (σ : Fin N → Bool) (x : Fin N → ℝ) : ℂ :=
  (∏ j, if σ j then tcDensity β α (x j) else conj (tcDensity β α (x j))) *
    ∏ p ∈ gaussianPairs N, pairPart α κ (σ p.1) (σ p.2) (x p.1) (x p.2) *
      pairPart α κ (σ p.2) (σ p.1) (x p.2) (x p.1)

theorem pairPart_same (α : ℂ) (κ : ℝ) (s : Bool) (x y : ℝ) :
    pairPart α κ s s x y * pairPart α κ s s y x =
      (if s then α else conj α)^2 * (((x-y)^2:ℝ):ℂ) := by
  simp only [pairPart,if_true]
  rw [abs_sub_comm y x,← sq_abs (x-y)]; push_cast; ring

theorem block_eq (β α : ℂ) (x : Fin m → ℝ) :
    (∏ i, tcDensity β α (x i)) *
      ∏ p ∈ gaussianPairs m, α^2 * (((x p.1 - x p.2)^2:ℝ):ℂ) = tcGaussBlock m β α x := by
  have c := gaussian_pairs_degree m
  rw [tcDensity_product,prod_mul_distrib,prod_const,tcGaussBlock,complexDensity,gaussianVandermonde,
    ← c]
  push_cast
  rw [div_pow,mul_comm 2 (gaussianPairs m).card,pow_add,pow_mul']
  ring

theorem mixed_split (β α : ℂ) (κ : ℝ) {σ : Fin (2*m) → Bool} (E : Fin m ⊕ Fin m ≃ Fin (2*m))
    (h1 : ∀ i, σ (E (.inl i)) = true) (h2 : ∀ i, σ (E (.inr i)) = false) (x : Fin (2*m) → ℝ) :
    mixed β α κ σ x = (κ:ℂ)^(2*m^2) * (tcGaussBlock m β α (fun i => x (E (.inl i))) *
      tcGaussBlock m (conj β) (conj α) (fun i => x (E (.inr i)))) := by
  unfold mixed
  rw [pairs_ordered (fun i j => pairPart α κ (σ i) (σ j) (x i) (x j)),← Equiv.prod_comp E,
    ← Equiv.prod_comp E (fun i => ∏ j, _)]
  simp only [← Equiv.prod_comp E (fun j => if _ ≠ j then _ else _)]
  simp only [Fintype.prod_sum_type,h1,h2,ne_eq,E.injective.eq_iff,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,not_false_eq_true,if_true,if_false,Bool.false_eq_true]
  have cross : ∀ x y : ℝ, pairPart α κ true false x y = κ ∧ pairPart α κ false true x y = κ := by
    intro x y; simp [pairPart]
  simp only [cross,prod_const,prod_mul_distrib,card_univ,Fintype.card_fin]
  have p1 := pairs_ordered (fun i j : Fin m => pairPart α κ true true (x (E (.inl i))) (x (E (.inl j))))
  have p2 := pairs_ordered (fun i j : Fin m => pairPart α κ false false (x (E (.inr i))) (x (E (.inr j))))
  simp only [ne_eq] at p1 p2
  rw [← p1,← p2]
  simp only [pairPart_same,if_true,Bool.false_eq_true,if_false]
  rw [← block_eq,← block_eq]
  simp only [tcDensity_conj]
  ring

theorem mixed_integral (β α : ℂ) (κ : ℝ) {σ : Fin (2*m) → Bool} (h : Even m σ) (ha : ‖α‖ = 1)
    (hb : 0 < (β*α^2).re) (hk : κ ≠ 0) :
    ∃ V : ℝ, 0 < V ∧ (∫ x, mixed β α κ σ x) = V := by
  obtain ⟨E,h1,h2⟩ := h.split
  have hβ : β ≠ 0 := by rintro rfl; simp at hb
  refine ⟨κ^(2*m^2)*(gaussianMass m ^ 2 * ‖β‖⁻¹ ^ (m^2)),?_,?_⟩
  · have := gaussian_mass_pos m
    have := norm_pos_iff.mpr hβ
    have : 0 < κ^(2*m^2) := by rw [pow_mul]; positivity
    positivity
  · simp only [mixed_split β α κ E h1 h2]
    let F : (Fin m ⊕ Fin m → ℝ) → ℂ := fun y => (κ:ℂ)^(2*m^2) *
      (tcGaussBlock m β α (fun i => y (.inl i)) * tcGaussBlock m (conj β) (conj α) (fun i => y (.inr i)))
    have e1 := (MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin (2*m) => ℝ) E)
      (volume_measurePreserving_piCongrLeft (fun _ : Fin (2*m) => ℝ) E)).integral_comp' F
    have e2 := (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ)).integral_comp'
      (fun y => (κ:ℂ)^(2*m^2) * (tcGaussBlock m β α y.1 * tcGaussBlock m (conj β) (conj α) y.2))
    have e3 : (∫ x : Fin (2*m) → ℝ, (κ:ℂ)^(2*m^2) * (tcGaussBlock m β α (fun i => x (E (.inl i))) *
        tcGaussBlock m (conj β) (conj α) (fun i => x (E (.inr i))))) =
        ∫ y : (Fin m → ℝ) × (Fin m → ℝ), (κ:ℂ)^(2*m^2) *
          (tcGaussBlock m β α y.1 * tcGaussBlock m (conj β) (conj α) y.2) := by
      refine Eq.trans ?_ (e1.trans e2)
      rfl
    rw [e3,integral_const_mul]
    change _ * (∫ y : (Fin m → ℝ) × (Fin m → ℝ), _ ∂(volume.prod volume)) = _
    rw [integral_prod_mul (tcGaussBlock m β α) (tcGaussBlock m (conj β) (conj α)),
      tcGaussBlock_integral,tcGaussBlock_integral,paired_gaussian_mass m ha hb]
    push_cast; ring

/-! ### Gegenbauer values -/

/-- The Gegenbauer polynomials by their generating series. -/
def gegen (m g : ℕ) (x : ℝ) : ℝ := coeff ℝ g (((1 - C ℝ (2*x) * X + X^2 : PowerSeries ℝ)⁻¹)^m)

theorem gegen_zero (m : ℕ) (x : ℝ) : gegen m 0 x = 1 := by
  simp [gegen,PowerSeries.coeff_zero_eq_constantCoeff]

theorem geo_pair {a : ℂ} (ha : a ≠ 0) :
    tailGeo a⁻¹ * tailGeo (conj a)⁻¹ =
      PowerSeries.map Complex.ofRealHom (rescale (‖a‖⁻¹) ((1 - C ℝ (2*(a.re/‖a‖)) * X + X^2 : PowerSeries ℝ)⁻¹)) := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hc : conj a ≠ 0 := (map_ne_zero _).mpr ha
  let P : PowerSeries ℝ := 1 - C ℝ (2*(a.re/‖a‖)) * X + X^2
  have cP : constantCoeff ℝ P ≠ 0 := by simp [P]
  have inv := PowerSeries.mul_inv_cancel P cP
  have i2 := congrArg (fun Q => PowerSeries.map Complex.ofRealHom (rescale (‖a‖⁻¹) Q)) inv
  simp only [map_mul,map_one] at i2
  have sum : a⁻¹ + (conj a)⁻¹ = ((2*(a.re/‖a‖)*‖a‖⁻¹:ℝ):ℂ) := by
    have h := Complex.add_conj a
    have k := Complex.mul_conj a
    rw [Complex.normSq_eq_norm_sq] at k
    have e : a⁻¹ + (conj a)⁻¹ = (a + conj a)/(a*conj a) := by field_simp; ring
    rw [e,h,k]
    push_cast; field_simp; ring
  have prod : a⁻¹ * (conj a)⁻¹ = ((‖a‖⁻¹^2:ℝ):ℂ) := by
    have k := Complex.mul_conj a
    rw [Complex.normSq_eq_norm_sq] at k
    rw [← mul_inv,k]; push_cast; rw [inv_pow]
  have fac : (1 - X * C ℂ a⁻¹) * (1 - X * C ℂ (conj a)⁻¹) =
      PowerSeries.map Complex.ofRealHom (rescale (‖a‖⁻¹) P) := by
    have r : rescale (‖a‖⁻¹) P = 1 - C ℝ (2*(a.re/‖a‖)*‖a‖⁻¹) * X + C ℝ (‖a‖⁻¹^2) * X^2 := by
      simp only [P,map_add,map_sub,map_one,map_mul,map_pow,rescale_X]
      have : rescale (‖a‖⁻¹) (C ℝ (2*(a.re/‖a‖))) = C ℝ (2*(a.re/‖a‖)) := by
        ext n; rw [coeff_rescale,coeff_C]; split_ifs with h <;> simp [h]
      simp only [map_mul] at this ⊢
      rw [this]; ring
    rw [r]
    simp only [map_add,map_sub,map_one,map_mul (PowerSeries.map Complex.ofRealHom),PowerSeries.map_C,map_pow,PowerSeries.map_X]
    change _ = 1 - C ℂ ((2*(a.re/‖a‖)*‖a‖⁻¹:ℝ):ℂ) * X +
      C ℂ ((‖a‖⁻¹:ℝ):ℂ)^2 * X^2
    rw [← map_pow,← Complex.ofReal_pow,← sum,← prod]
    simp only [map_add,map_mul]; ring
  have g1 := tail_geo_cancel a⁻¹
  have g2 := tail_geo_cancel (conj a)⁻¹
  rw [← fac] at i2
  calc tailGeo a⁻¹ * tailGeo (conj a)⁻¹
      = tailGeo a⁻¹ * tailGeo (conj a)⁻¹ * ((1 - X * C ℂ a⁻¹) * (1 - X * C ℂ (conj a)⁻¹) *
          PowerSeries.map Complex.ofRealHom (rescale (‖a‖⁻¹) P⁻¹)) := by rw [i2,mul_one]
    _ = ((1 - X * C ℂ a⁻¹) * tailGeo a⁻¹) * ((1 - X * C ℂ (conj a)⁻¹) * tailGeo (conj a)⁻¹) *
          PowerSeries.map Complex.ofRealHom (rescale (‖a‖⁻¹) P⁻¹) := by ring
    _ = _ := by rw [g1,g2,one_mul,one_mul]

/-- The saddle belonging to a side. -/
def saddle (a : ℂ) (s : Bool) : ℂ := if s then a else conj a

theorem saddle_ne {a : ℂ} (ha : a ≠ 0) (s : Bool) : saddle a s ≠ 0 := by
  cases s
  · simpa [saddle] using ha
  · simpa [saddle] using ha

theorem schur_even {σ : Fin (2*m) → Bool} (h : Even m σ) {a : ℂ} (ha : a ≠ 0) (g : ℕ) :
    oneRowSchur (fun j => (saddle a (σ j))⁻¹) g = ((‖a‖⁻¹^g * gegen m g (a.re/‖a‖) : ℝ):ℂ) := by
  obtain ⟨E,h1,h2⟩ := h.split
  have p : (∏ j, tailGeo (saddle a (σ j))⁻¹) = (tailGeo a⁻¹ * tailGeo (conj a)⁻¹)^m := by
    rw [← Equiv.prod_comp E,Fintype.prod_sum_type]
    simp [h1,h2,saddle,mul_pow]
  rw [oneRowSchur,p,geo_pair ha,← map_pow,← map_pow,PowerSeries.coeff_map,coeff_rescale]
  rfl

end SignLaws.Master
