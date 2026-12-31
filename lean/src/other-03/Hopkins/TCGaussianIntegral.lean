import Hopkins.TCSaddlePair
import Hopkins.GaussianBridge
import Hopkins.GaussianContinuation

/-!
# The joint Gaussian integral on eight real variables

The four consecutive blocks have lengths 1, 1, 3, 3. Splitting the
Lebesgue measure by the canonical equivalence gives four independent
complex integrals. Each block of size three contributes six tangent
powers from the squared Vandermonde and three from the differential.
-/
noncomputable section
namespace Hopkins
open MeasureTheory
open scoped ComplexConjugate

def tcJointDensity (β α δ γ : ℂ) (y : Fin 8 → ℝ) : ℂ :=
  let X : Fin 3 → ℝ := ![y 2,y 3,y 4]
  let Y : Fin 3 → ℝ := ![y 5,y 6,y 7]
  (tcDensity β α (y 0) * conj (tcDensity β α (y 1))) *
    (∏ i : Fin 3, tcDensity δ γ (X i)) * (∏ i : Fin 3, conj (tcDensity δ γ (Y i))) *
    localCube γ X * localCube (conj γ) Y

variable {d m : ℕ} {β α δ γ : ℂ}

def tcGaussSplit (d m : ℕ) :
    (Fin (d+m) → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin m → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (d+m) => ℝ)
    (finSumFinEquiv (m := d) (n := m))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

theorem tcGaussSplit_preserving (d m : ℕ) :
    MeasurePreserving (tcGaussSplit d m) volume (volume.prod volume) := by
  have hf := (volume_measurePreserving_piCongrLeft (fun _ : Fin (d+m) => ℝ)
    (finSumFinEquiv (m := d) (n := m))).symm
  have hg := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin m => ℝ)
  exact hg.comp hf

def tcGaussJoin (f : (Fin d → ℝ) → ℂ) (g : (Fin m → ℝ) → ℂ) (y : Fin (d+m) → ℝ) : ℂ :=
  f (y ∘ Fin.castAdd m) * g (y ∘ Fin.natAdd d)

theorem tcGaussJoin_integrable {f : (Fin d → ℝ) → ℂ} {g : (Fin m → ℝ) → ℂ}
    (hf : Integrable f) (hg : Integrable g) : Integrable (tcGaussJoin f g) := by
  have h := tcGaussSplit_preserving d m
  exact (h.integrable_comp_emb (tcGaussSplit d m).measurableEmbedding).mpr (hf.mul_prod hg)

theorem tcGaussJoin_integral (f : (Fin d → ℝ) → ℂ) (g : (Fin m → ℝ) → ℂ) :
    (∫ y, tcGaussJoin f g y) = (∫ x, f x) * ∫ x, g x := by
  have h := (tcGaussSplit_preserving d m).integral_comp' (fun x => f x.1 * g x.2)
  exact h.trans (integral_prod_mul f g)

def tcGaussBlock (m : ℕ) (β α : ℂ) (x : Fin m → ℝ) : ℂ :=
  α^(m^2) * complexDensity (β*α^2) x / (((2*Real.pi)^m : ℝ) : ℂ)

theorem tcGaussBlock_integrable (m : ℕ) (hb : 0 < (β*α^2).re) :
    Integrable (tcGaussBlock m β α) :=
  ((complex_density_integrable m hb).const_mul _).div_const _

theorem tcGaussBlock_integral (m : ℕ) (β α : ℂ) :
    (∫ y, tcGaussBlock m β α y) = α^(m^2) * complexMass m (β*α^2) := by
  rw [complexMass,← mul_div_assoc,← integral_const_mul,← integral_div]
  rfl

theorem tcDensity_product (β α : ℂ) (x : Fin m → ℝ) :
    (∏ i, tcDensity β α (x i)) =
      (α / (2*Real.pi))^m *
        Complex.exp ((β*α^2) * ((-gaussianRadius x/2 : ℝ) : ℂ)) := by
  simp only [tcDensity,tcGaussian,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,
    ← Complex.exp_sum,← Finset.sum_div,← Finset.mul_sum,gaussianRadius]
  congr 2
  push_cast
  ring

theorem tcGaussBlock_one (β α : ℂ) (x : Fin 1 → ℝ) :
    tcGaussBlock 1 β α x = tcDensity β α (x 0) := by
  rw [← Fin.prod_univ_one (fun i => tcDensity β α (x i)),tcDensity_product,
    tcGaussBlock,complexDensity,gaussianVandermonde,show gaussianPairs 1 = ∅ from by decide,
    Finset.prod_empty]
  norm_num
  ring

theorem tcGaussBlock_three (β α : ℂ) (x : Fin 3 → ℝ) :
    tcGaussBlock 3 β α x = (∏ i, tcDensity β α (x i)) * localCube α x := by
  rw [tcDensity_product,tcGaussBlock,complexDensity,localCube]
  norm_num
  ring

theorem tc_joint_split (β α δ γ : ℂ) :
    tcJointDensity β α δ γ =
      tcGaussJoin (tcGaussJoin (tcGaussBlock 1 β α) (tcGaussBlock 1 (conj β) (conj α)))
        (tcGaussJoin (tcGaussBlock 3 δ γ) (tcGaussBlock 3 (conj δ) (conj γ))) := by
  funext y
  have hX : (y ∘ Fin.natAdd 2) ∘ Fin.castAdd 3 = ![y 2,y 3,y 4] := by
    funext i
    fin_cases i <;> rfl
  have hY : (y ∘ Fin.natAdd 2) ∘ Fin.natAdd 3 = ![y 5,y 6,y 7] := by
    funext i
    fin_cases i <;> rfl
  have h₀ : ((y ∘ Fin.castAdd 6) ∘ Fin.castAdd 1) 0 = y 0 := rfl
  have h₁ : ((y ∘ Fin.castAdd 6) ∘ Fin.natAdd (m:=1) 1) 0 = y 1 := rfl
  simp only [tcJointDensity,tcGaussJoin,tcGaussBlock_one,tcGaussBlock_three,hX,hY,h₀,h₁,
    tcDensity_conj]
  ring

theorem tc_joint_integrable (hb : 0 < (β*α^2).re) (hd : 0 < (δ*γ^2).re) :
    Integrable (tcJointDensity β α δ γ) := by
  have hb' : 0 < (conj β * conj α ^ 2).re := by rwa [← map_pow,← map_mul,Complex.conj_re]
  have hd' : 0 < (conj δ * conj γ ^ 2).re := by rwa [← map_pow,← map_mul,Complex.conj_re]
  rw [tc_joint_split]
  exact tcGaussJoin_integrable
    (tcGaussJoin_integrable (tcGaussBlock_integrable 1 hb) (tcGaussBlock_integrable 1 hb'))
    (tcGaussJoin_integrable (tcGaussBlock_integrable 3 hd) (tcGaussBlock_integrable 3 hd'))

theorem tc_joint_evaluation (hb : 0 < (β*α^2).re) (hd : 0 < (δ*γ^2).re) :
    Integrable (tcJointDensity β α δ γ) ∧
    (∫ y, tcJointDensity β α δ γ y) = pairMass 1 α β * pairMass 3 γ δ := by
  refine ⟨tc_joint_integrable hb hd,?_⟩
  rw [tc_joint_split,tcGaussJoin_integral (d:=1+1) (m:=3+3),
    tcGaussJoin_integral (d:=1) (m:=1),tcGaussJoin_integral (d:=3) (m:=3)]
  simp only [tcGaussBlock_integral,pairMass]

theorem tc_joint_integral (_ha : ‖α‖ = 1) (_hg : ‖γ‖ = 1) (hb : 0 < (β*α^2).re)
    (hd : 0 < (δ*γ^2).re) :
    (∫ y, tcJointDensity β α δ γ y) = pairMass 1 α β * pairMass 3 γ δ :=
  (tc_joint_evaluation hb hd).2

end Hopkins
