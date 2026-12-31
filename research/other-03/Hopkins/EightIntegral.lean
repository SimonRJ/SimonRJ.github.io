import Hopkins.ContourIntegral
import Hopkins.TorusIntegral
import Hopkins.Rows

/-!
# Separate core and eight-tail integration

No hypothesis on the dependence of a tail contour on the core parameter
is needed. The inner integral is exactly a finite Laurent polynomial in
the core coordinates. This is an iterated integral, with no exchange of
orders of integration.
-/
noncomputable section
namespace Hopkins
open MeasureTheory OPAC038 OPAC038.FrobeniusPoly

variable {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
variable {μ : Measure Ω} {ν : Measure Υ} {d : ℕ}

/-- Monomial identities on a core, including the empty list. -/
structure CoreMoments (μ : Measure Ω) (Z : Ω → Fin d → ℂˣ) (J : Ω → ℂ) : Prop where
  integrable : ∀ u : Fin d → ℤ, Integrable (fun x => J x * ∏ i, (Z x i : ℂ) ^ u i) μ
  integral : ∀ u : Fin d → ℤ,
    (∫ x, J x * (∏ i, (Z x i : ℂ) ^ u i) ∂μ) = if u = 0 then 1 else 0

theorem MonomialMoments.core {Z : Ω → Fin (d+1) → ℂˣ} {J : Ω → ℂ}
    (h : MonomialMoments μ Z J) : CoreMoments μ Z J := ⟨h.integrable, h.integral⟩

theorem MonomialMoments.scale {Z : Ω → Fin (d+1) → ℂˣ} {J : Ω → ℂ}
    (h : MonomialMoments μ Z J) (ρ : Fin (d+1) → ℂˣ) :
    MonomialMoments μ (fun x i => ρ i * Z x i) J := by
  have he (u : E d) (x : Ω) : J x * laurentMon (fun i => ρ i * Z x i) u =
      laurentMon ρ u * (J x * laurentMon (Z x) u) := by
    simp only [laurentMon, Units.val_mul, mul_zpow, Finset.prod_mul_distrib]
    rw [mul_left_comm]
  constructor
  · intro u
    simp only [he]
    exact (h.integrable u).const_mul _
  intro u
  simp only [he, integral_const_mul, h.integral]
  by_cases hu : u = 0
  · simp [hu,laurentMon]
  · simp [hu]

/-- The same loop family can be scaled separately in every coordinate. -/
theorem rescaled_contour_moments {C : Fin (d+1) → ℝ → ℂ} (hw : ∀ i, OneTurn (C i))
    (hs : ∀ i, ContDiffOn ℝ 1 (C i) (Set.Icc 0 1)) (ρ : Fin (d+1) → ℂˣ) :
    MonomialMoments (cubeMeasure d) (fun x i => ρ i * contourNodes C x i) (contourJacobian C) :=
  (contour_moments hw hs).scale ρ

/-- Evaluate the Laurent polynomial of a row consisting of the core and two
tail clusters. All power sums include both lists from the outset. -/
def eightKernel (H : List ℕ) (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin d → ℂˣ) (w : Fin 8 → ℂˣ) : ℂ :=
  let y := Fin.append z w
  (∏ i, (y i : ℂ) ^ (-Character.target (appended H t₁ t₂ L) i.val)) *
    ((∏ j ∈ Finset.range (d+8), ∏ i ∈ Finset.range j, (1 - node (r:=d+7) y j / node (r:=d+7) y i)) *
     ∏ k ∈ Finset.range n, (∑ i, (y i : ℂ) ^ (k+1)) ^ f (k+1))

variable {Z : Ω → Fin d → ℂˣ} {J : Ω → ℂ} {W : Ω → Υ → Fin 8 → ℂˣ} {K : Ω → Υ → ℂ}

private theorem split_constant (u : E (d+7)) :
    u = 0 ↔ (fun i : Fin d => u (Fin.castAdd 8 i)) = 0 ∧
      (fun i : Fin 8 => u (Fin.natAdd d i)) = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨hl,hr⟩
    funext i
    exact Fin.addCases (m:=d) (n:=8) (fun j => congrFun hl j) (fun j => congrFun hr j) i

omit [MeasurableSpace Ω] in
private theorem split_integral (hw : ∀ x, MonomialMoments ν (W x) (K x))
    (u : E (d+7)) (x : Ω) :
    Integrable (fun y => K x y * laurentMon (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) u) ν ∧
    (∫ y, K x y * laurentMon (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) u ∂ν) =
      (∏ i, (Z x i : ℂ) ^ u (Fin.castAdd 8 i)) *
        if (fun i : Fin 8 => u (Fin.natAdd d i)) = 0 then 1 else 0 := by
  let v : E 7 := fun i => u (Fin.natAdd d i)
  have h (y : Υ) : K x y * laurentMon (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) u =
      (∏ i, (Z x i : ℂ) ^ u (Fin.castAdd 8 i)) * (K x y * laurentMon (W x y) v) := by
    unfold laurentMon
    rw [Fin.prod_univ_add (a := d) (b := 8)]
    simp only [Fin.append_left, Fin.append_right, v]
    rw [mul_left_comm]
  simp only [h, integral_const_mul]
  exact ⟨((hw x).integrable v).const_mul _,congrArg (_ * ·) ((hw x).integral v)⟩

/-- Both integrations exist, and successive integration extracts exactly
the constant coefficient. The tail rule can vary with the outer parameter. -/
theorem eight_polynomial (hz : CoreMoments μ Z J)
    (hw : ∀ x, MonomialMoments ν (W x) (K x)) (p : Poly (d+7)) :
    (∀ x, Integrable (fun y => K x y * evaluate (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) p) ν) ∧
    Integrable (fun x => J x * ∫ y, K x y * evaluate (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) p ∂ν) μ ∧
    (∫ x, J x * (∫ y, K x y * evaluate (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) p ∂ν) ∂μ) =
      (p 0 : ℂ) := by
  classical
  induction p using AddMonoidAlgebra.induction_on with
  | hM u =>
    change (∀ x, Integrable (fun y => K x y * evaluate (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) (mono u)) ν) ∧
      Integrable (fun x => J x * ∫ y, K x y * evaluate (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) (mono u) ∂ν) μ ∧
      (∫ x, J x * (∫ y, K x y * evaluate (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) (mono u) ∂ν) ∂μ) =
        ((mono u) 0 : ℂ)
    simp only [evaluate_mono]
    refine ⟨fun x => (split_integral (Z := Z) hw u x).1, ?_⟩
    simp_rw [fun x => (split_integral (Z := Z) hw u x).2]
    rw [mono,AddMonoidAlgebra.single_apply]
    by_cases hr : (fun i : Fin 8 => u (Fin.natAdd d i)) = 0
    · simp only [if_pos hr,mul_one]
      refine ⟨hz.integrable _,?_⟩
      rw [hz.integral]
      simp [split_constant,hr]
    · simp [split_constant,hr]
  | hadd p q hp hq =>
    simp only [map_add,mul_add,add_coeff,Int.cast_add]
    refine ⟨fun x => (hp.1 x).add (hq.1 x),?_⟩
    simp_rw [fun x => integral_add (hp.1 x) (hq.1 x),mul_add]
    exact ⟨hp.2.1.add hq.2.1,(integral_add hp.2.1 hq.2.1).trans
      (congrArg₂ (· + ·) hp.2.2 hq.2.2)⟩
  | hsmul a p hp =>
    have smul : (a • p) 0 = a * p 0 := by
      change a • p 0 = _
      exact smul_eq_mul a (p 0)
    have sc (x : Ω) (y : Υ) :
        K x y * evaluate (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) (a • p) =
        (a : ℂ) * (K x y * evaluate (r := d+7) (Fin.append (n := 8) (Z x) (W x y)) p) := by
      rw [map_smul,zsmul_eq_mul,mul_left_comm]
    rw [smul,Int.cast_mul]
    simp only [sc,integral_const_mul,mul_left_comm (J _) (a : ℂ)]
    exact ⟨fun x => (hp.1 x).const_mul _,hp.2.1.const_mul _,congrArg ((a : ℂ) * ·) hp.2.2⟩


def rowPolynomial (row : List ℕ) (r n : ℕ) (f : ℕ → ℕ) : Poly r :=
  mono (fun i : Fin (r+1) => -Character.target row i.val) *
    (normalisedV r * cycleProduct r n f)

theorem rowPolynomial_constant (row : List ℕ) (n : ℕ) (f : ℕ → ℕ) :
    (rowPolynomial row (row.length-1) n f) 0 = Character.value n row f := by
  let r := row.length - 1
  have he : (0 : E r) - (fun i : Fin (r+1) => -Character.target row i.val) =
      addr r (Character.target row) (row.getLast?.getD 0) := by
    funext i
    simp only [Pi.sub_apply,Pi.zero_apply,zero_sub,neg_neg,addr]
    split
    · next h => rw [h,List.getLast?_eq_getElem?]; rfl
    · rfl
  unfold rowPolynomial
  rw [mul_comm, mono_coeff]
  exact (congrArg ((normalisedV r * cycleProduct r n f) ·) he).trans
    (value_laurent row n f).symm

theorem eight_evaluation (H : List ℕ) (t₁ t₂ L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    (z : Fin d → ℂˣ) (w : Fin 8 → ℂˣ) :
    evaluate (r := d+7) (Fin.append (n:=8) z w)
      (rowPolynomial (appended H t₁ t₂ L) (d+7) n f) = eightKernel H t₁ t₂ L n f z w := by
  rw [rowPolynomial,map_mul,evaluate_mono,map_mul,evaluate_cycles _ n hn,normalisedV,
    evaluate_vandermonde_prefix]
  rfl

theorem eight_extraction_full (H : List ℕ) (t₁ t₂ L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin H.length → ℂˣ}
    (hz : CoreMoments μ Z J) (hw : ∀ x, MonomialMoments ν (W x) (K x)) :
    (∀ x, Integrable (fun y => K x y * eightKernel H t₁ t₂ L n f (Z x) (W x y)) ν) ∧
    Integrable (fun x => J x * ∫ y, K x y * eightKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν) μ ∧
    (∫ x, J x * (∫ y, K x y * eightKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν) ∂μ) =
      (Character.value n (appended H t₁ t₂ L) f : ℂ) := by
  have hp := eight_polynomial hz hw
    (rowPolynomial (appended H t₁ t₂ L) (H.length + 7) n f)
  have hl : (appended H t₁ t₂ L).length - 1 = H.length + 7 := by
    simp only [appended, List.length_append, tail, List.length_cons, List.length_nil]
    omega
  have hc := rowPolynomial_constant (appended H t₁ t₂ L) n f
  rw [hl] at hc
  simp only [eight_evaluation H t₁ t₂ L n hn f,hc] at hp
  exact hp

theorem eight_extraction (H : List ℕ) (t₁ t₂ L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin H.length → ℂˣ}
    (hz : CoreMoments μ Z J) (hw : ∀ x, MonomialMoments ν (W x) (K x)) :
    Integrable (fun x => J x * ∫ y, K x y * eightKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν) μ ∧
    (∫ x, J x * (∫ y, K x y * eightKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν) ∂μ) =
      (Character.value n (appended H t₁ t₂ L) f : ℂ) :=
  (eight_extraction_full H t₁ t₂ L n hn f hz hw).2

theorem eight_extraction_real (H : List ℕ) (t₁ t₂ L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin H.length → ℂˣ}
    (hz : CoreMoments μ Z J) (hw : ∀ x, MonomialMoments ν (W x) (K x)) :
    Integrable (fun x => (J x * ∫ y, K x y * eightKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν).re) μ ∧
    (∫ x, (J x * (∫ y, K x y * eightKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν)).re ∂μ) =
      (Character.value n (appended H t₁ t₂ L) f : ℝ) := by
  obtain ⟨hg,he⟩ := eight_extraction H t₁ t₂ L n hn f hz hw
  exact ⟨hg.re,(integral_re hg).trans ((congrArg Complex.re he).trans (Complex.intCast_re _))⟩

end Hopkins
