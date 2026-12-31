import Hopkins.EightIntegral

/-!
# Exact permutation average at the tail

Reindexing the nodes preserves all monomial moments. Every permuted
integrand therefore integrates to the same coefficient. The average
below is over the two clusters separately, not over the eight nodes
as one cluster.
-/
noncomputable section
namespace Hopkins
open MeasureTheory OPAC038 OPAC038.FrobeniusPoly

variable {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
variable {μ : Measure Ω} {ν : Measure Υ} {d : ℕ}

theorem MonomialMoments.reindex {Z : Ω → Fin (d+1) → ℂˣ} {J : Ω → ℂ}
    (h : MonomialMoments μ Z J) (σ : Equiv.Perm (Fin (d+1))) :
    MonomialMoments μ (fun x i => Z x (σ i)) J := by
  have he (u : E d) (x : Ω) : laurentMon (fun i => Z x (σ i)) u =
      laurentMon (Z x) (u ∘ σ.symm) := by
    unfold laurentMon
    rw [← Equiv.prod_comp σ (fun i => (Z x i : ℂ) ^ ((u ∘ σ.symm) i))]
    simp
  constructor
  · intro u
    simp only [he]
    exact h.integrable _
  intro u
  simp only [he, h.integral]
  have e : u ∘ σ.symm = 0 ↔ u = 0 := by
    constructor
    · intro hu
      funext i
      simpa using congrFun hu (σ i)
    · rintro rfl
      rfl
  simp only [e]

abbrev ClusterPerm := Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6)

def clusterPerm (σ : ClusterPerm) : Equiv.Perm (Fin 8) :=
  (finSumFinEquiv (m:=2) (n:=6)).permCongr (Equiv.sumCongr σ.1 σ.2)

theorem clusterPerm_left (σ : ClusterPerm) (i : Fin 2) :
    clusterPerm σ (Fin.castAdd 6 i) = Fin.castAdd 6 (σ.1 i) := by
  change (finSumFinEquiv (m:=2) (n:=6)).permCongr _ (finSumFinEquiv (.inl i)) = _
  simp [Equiv.permCongr_apply]
  rfl

theorem clusterPerm_right (σ : ClusterPerm) (i : Fin 6) :
    clusterPerm σ (Fin.natAdd 2 i) = Fin.natAdd 2 (σ.2 i) := by
  change (finSumFinEquiv (m:=2) (n:=6)).permCongr _ (finSumFinEquiv (.inr i)) = _
  simp [Equiv.permCongr_apply]
  rfl

theorem clusterPerm_card : Fintype.card ClusterPerm = 1440 := by
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  rfl

def averageKernel (H : List ℕ) (t₁ t₂ L n : ℕ) (f : ℕ → ℕ)
    (z : Fin d → ℂˣ) (w : Fin 8 → ℂˣ) : ℂ :=
  (1440 : ℂ)⁻¹ * ∑ σ : ClusterPerm,
    eightKernel H t₁ t₂ L n f z (fun i => w (clusterPerm σ i))

variable {W : Ω → Υ → Fin 8 → ℂˣ} {K : Ω → Υ → ℂ} {J : Ω → ℂ}

theorem average_extraction_full (H : List ℕ) (t₁ t₂ L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin H.length → ℂˣ}
    (hz : CoreMoments μ Z J) (hw : ∀ x, MonomialMoments ν (W x) (K x)) :
    (∀ x, Integrable (fun y => K x y * averageKernel H t₁ t₂ L n f (Z x) (W x y)) ν) ∧
    Integrable (fun x => J x * ∫ y, K x y * averageKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν) μ ∧
    (∫ x, J x * (∫ y, K x y * averageKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν) ∂μ) =
      (Character.value n (appended H t₁ t₂ L) f : ℂ) := by
  let F (σ : ClusterPerm) (x : Ω) (y : Υ) :=
    K x y * eightKernel H t₁ t₂ L n f (Z x) (fun i => W x y (clusterPerm σ i))
  let G (σ : ClusterPerm) (x : Ω) := J x * ∫ y, F σ x y ∂ν
  have h (σ : ClusterPerm) : (∀ x, Integrable (F σ x) ν) ∧
      Integrable (G σ) μ ∧ (∫ x, G σ x ∂μ) = (Character.value n (appended H t₁ t₂ L) f : ℂ) :=
    eight_extraction_full H t₁ t₂ L n hn f hz
       (fun x => (hw x).reindex (clusterPerm σ))
  have hf (x : Ω) (y : Υ) :
      K x y * averageKernel H t₁ t₂ L n f (Z x) (W x y) =
        (1440:ℂ)⁻¹ * ∑ σ, F σ x y := by
    unfold averageKernel F
    rw [mul_left_comm,Finset.mul_sum]
  have hg (x : Ω) :
      J x * (∫ y, K x y * averageKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν) =
        (1440:ℂ)⁻¹ * ∑ σ, G σ x := by
    simp only [hf,integral_const_mul]
    rw [integral_finset_sum _ (fun σ _ => (h σ).1 x),mul_left_comm,Finset.mul_sum]
  have hi (σ : ClusterPerm) (_ : σ ∈ Finset.univ) := (h σ).2.1
  refine ⟨?_,?_⟩
  · intro x
    simp only [hf]
    exact (integrable_finset_sum _ (fun σ _ => (h σ).1 x)).const_mul _
  simp only [hg]
  refine ⟨(integrable_finset_sum _ hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ hi]
  simp_rw [fun σ => (h σ).2.2]
  rw [Finset.sum_const,Finset.card_univ,clusterPerm_card,nsmul_eq_mul]
  norm_num
  ring

theorem average_extraction_real (H : List ℕ) (t₁ t₂ L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ)
    {Z : Ω → Fin H.length → ℂˣ}
    (hz : CoreMoments μ Z J) (hw : ∀ x, MonomialMoments ν (W x) (K x)) :
    Integrable (fun x => (J x * ∫ y, K x y * averageKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν).re) μ ∧
    (∫ x, (J x * (∫ y, K x y * averageKernel H t₁ t₂ L n f (Z x) (W x y) ∂ν)).re ∂μ) =
      (Character.value n (appended H t₁ t₂ L) f : ℝ) := by
  obtain ⟨_,hg,he⟩ := average_extraction_full H t₁ t₂ L n hn f hz hw
  exact ⟨hg.re,(integral_re hg).trans ((congrArg Complex.re he).trans (Complex.intCast_re _))⟩

end Hopkins
