import Hopkins.PeakIntegral
import Hopkins.RescaledTail

/-!
# Permutation average on each block of the actual core

The same set of permutations acts on the full integral and the core-only
density. Permuting the nodes preserves the monomial extraction rule,
including when the outer rule has a nonconstant Jacobian. No assumption
of permutation symmetry of that Jacobian is made.
-/
noncomputable section
namespace Hopkins
open MeasureTheory OPAC038 OPAC038.FrobeniusPoly

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : Ω → ℂ} {d : ℕ}

theorem CoreMoments.reindex {Z : Ω → Fin d → ℂˣ}
    (h : CoreMoments μ Z J) (π : Equiv.Perm (Fin d)) :
    CoreMoments μ (fun x => Z x ∘ π) J := by
  have he (u : Fin d → ℤ) (x : Ω) : (∏ i, ((Z x ∘ π) i : ℂ) ^ u i) =
      ∏ i, (Z x i : ℂ) ^ ((u ∘ π.symm) i) := by
    rw [← Equiv.prod_comp π (fun i => (Z x i : ℂ) ^ ((u ∘ π.symm) i))]
    simp
  constructor
  · intro u
    simp only [he]
    exact h.integrable _
  intro u
  simp only [he,h.integral]
  have e : u ∘ π.symm = 0 ↔ u = 0 := by
    constructor
    · intro hu
      funext i
      simpa using congrFun hu (π i)
    · rintro rfl
      rfl
  simp only [e]

def heightPerms (A : Layout) : Finset (Equiv.Perm (Fin A.H.length)) :=
  Finset.univ.filter fun π => ∀ i, A.H.get (π i) = A.H.get i

theorem mem_heightPerms (A : Layout) (π : Equiv.Perm (Fin A.H.length)) :
    π ∈ heightPerms A ↔ ∀ i, A.H.get (π i) = A.H.get i := by
  simp [heightPerms]

theorem heightPerms_positive (A : Layout) : 0 < (heightPerms A).card :=
  Finset.card_pos.mpr ⟨Equiv.refl _,(mem_heightPerms _ _).mpr (fun _ => rfl)⟩

def coreAvg (A : Layout) (F : (Fin A.H.length → ℂˣ) → ℂ)
    (z : Fin A.H.length → ℂˣ) : ℂ :=
  ((heightPerms A).card : ℂ)⁻¹ * ∑ π ∈ heightPerms A, F (z ∘ π)

theorem coreAvg_integrable (A : Layout) (F : (Fin A.H.length → ℂˣ) → ℂ)
    {Z : Ω → Fin A.H.length → ℂˣ}
    (h : ∀ π ∈ heightPerms A, Integrable (fun x => J x * F (Z x ∘ π)) μ) :
    Integrable (fun x => J x * coreAvg A F (Z x)) μ := by
  have e (x : Ω) : J x * coreAvg A F (Z x) =
      ((heightPerms A).card : ℂ)⁻¹ * ∑ π ∈ heightPerms A, J x * F (Z x ∘ π) := by
    rw [coreAvg,mul_left_comm,Finset.mul_sum]
  simp only [e]
  exact (integrable_finset_sum _ h).const_mul _

theorem coreAvg_integral (A : Layout) (F : (Fin A.H.length → ℂˣ) → ℂ)
    {Z : Ω → Fin A.H.length → ℂˣ} {v : ℂ}
    (h : ∀ π ∈ heightPerms A, Integrable (fun x => J x * F (Z x ∘ π)) μ ∧
      (∫ x, J x * F (Z x ∘ π) ∂μ) = v) :
    (∫ x, J x * coreAvg A F (Z x) ∂μ) = v := by
  have e (x : Ω) : J x * coreAvg A F (Z x) =
      ((heightPerms A).card : ℂ)⁻¹ * ∑ π ∈ heightPerms A, J x * F (Z x ∘ π) := by
    rw [coreAvg,mul_left_comm,Finset.mul_sum]
  simp only [e]
  rw [integral_const_mul,integral_finset_sum _ (fun π hp => (h π hp).1)]
  rw [Finset.sum_congr rfl (fun π hp => (h π hp).2), Finset.sum_const,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (heightPerms_positive A).ne') _

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}

def symPeak (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ) : ℂ :=
  coreAvg A (fun y => peakIntegral ha hb A L n f y (fun _ => 1)) z

theorem sym_extraction (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin A.H.length → ℂˣ} (hz : CoreMoments μ Z J) :
    Integrable (fun x => J x * symPeak ha hb A L n f (Z x)) μ ∧
    (∫ x, J x * symPeak ha hb A L n f (Z x) ∂μ) = (Character.value n (A.row L) f : ℂ) := by
  have h (π : Equiv.Perm (Fin A.H.length)) :=
    peak_extraction ha hb A L n hn f (hz.reindex π) (fun _ _ => 1)
  unfold symPeak
  exact ⟨coreAvg_integrable _ _ (fun π _ => (h π).1),
    coreAvg_integral _ _ (fun π _ => h π)⟩

theorem sym_extraction_real (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin A.H.length → ℂˣ} (hz : CoreMoments μ Z J) :
    Integrable (fun x => (J x * symPeak ha hb A L n f (Z x)).re) μ ∧
    (∫ x, (J x * symPeak ha hb A L n f (Z x)).re ∂μ) = (Character.value n (A.row L) f : ℝ) := by
  obtain ⟨hi,he⟩ := sym_extraction ha hb A L n hn f hz
  exact ⟨hi.re,(integral_re hi).trans ((congrArg Complex.re he).trans (Complex.intCast_re _))⟩

def symCore (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ) : ℂ :=
  coreAvg A (fun y => targetProduct A.H y * weylProduct y *
    corePowers n (omitOnes f (tailDegree A.first A.second L)) y) z

theorem core_density_integrable (H : List ℕ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin d → ℂˣ} (hz : CoreMoments μ Z J) :
    Integrable (fun x => J x * (targetProduct H (Z x) * weylProduct (Z x) *
       corePowers n f (Z x))) μ := by
  cases d with
  | zero =>
    have hj : Integrable J μ := by simpa using hz.integrable 0
    simpa [targetProduct,weylProduct,corePowers,tracePower] using
      hj.mul_const (∏ k ∈ Finset.range n, (0:ℂ) ^ f (k+1))
  | succ r =>
    have hm : MonomialMoments μ Z J := ⟨hz.integrable,hz.integral⟩
    have h := (hm.extract (normalisedV r * cycleProduct r n f)
      (fun i : Fin (r+1) => Character.target H i.val)).1
    simp only [map_mul, normalisedV, evaluate_vandermonde_prefix, evaluate_cycles _ n hn,
      laurentMon,Pi.neg_apply] at h
    simp only [mul_assoc]
    exact h

theorem symCore_integrable (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin A.H.length → ℂˣ} (hz : CoreMoments μ Z J) :
    Integrable (fun x => J x * symCore A L n f (Z x)) μ := by
  apply coreAvg_integrable
  intro π _
  exact core_density_integrable A.H n hn _ (hz.reindex π)

end Hopkins
