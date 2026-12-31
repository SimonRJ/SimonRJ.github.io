import Hopkins.SymCore

/-!
# Invariance of the inner integral at every core point

For a fixed list of nonzero core nodes, two different tail rules give
equal answers as soon as both have the required monomial moments.
In particular the rescaling may depend on the core point. The result
does not require any lower bound on a power sum.
-/
noncomputable section
namespace Hopkins
open MeasureTheory OPAC038 OPAC038.FrobeniusPoly

variable {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
variable {μ : Measure Ω} {ν : Measure Υ} {d : ℕ}
variable {W : Ω → Fin 8 → ℂˣ} {K : Ω → ℂ} {W' : Υ → Fin 8 → ℂˣ} {K' : Υ → ℂ}

private theorem inner_moment (hw : MonomialMoments μ W K) (u : E (d+7)) (z : Fin d → ℂˣ) :
    Integrable (fun y => K y * laurentMon (r:=d+7) (Fin.append (n:=8) z (W y)) u) μ ∧
    (∫ y, K y * laurentMon (r:=d+7) (Fin.append (n:=8) z (W y)) u ∂μ) =
      (∏ i, (z i : ℂ) ^ u (Fin.castAdd 8 i)) *
        if (fun i : Fin 8 => u (Fin.natAdd d i)) = 0 then 1 else 0 := by
  let v : E 7 := fun i => u (Fin.natAdd d i)
  have h (y : Ω) : K y * laurentMon (r:=d+7) (Fin.append (n:=8) z (W y)) u =
      (∏ i, (z i : ℂ) ^ u (Fin.castAdd 8 i)) * (K y * laurentMon (W y) v) := by
    unfold laurentMon
    rw [Fin.prod_univ_add (a := d) (b := 8)]
    simp only [Fin.append_left, Fin.append_right, v]
    rw [mul_left_comm]
  simp only [h, integral_const_mul]
  exact ⟨(hw.integrable v).const_mul _,congrArg (_ * ·) (hw.integral v)⟩

def innerPoly (z : Fin d → ℂˣ) (p : Poly (d+7)) (w : Fin 8 → ℂˣ) : ℂ :=
  evaluate (r:=d+7) (Fin.append (n:=8) z w) p

theorem inner_polynomial_independent (hw : MonomialMoments μ W K) (hw' : MonomialMoments ν W' K')
    (z : Fin d → ℂˣ) (p : Poly (d+7)) :
    Integrable (fun y => K y * innerPoly z p (W y)) μ ∧
    Integrable (fun y => K' y * innerPoly z p (W' y)) ν ∧
    (∫ y, K y * innerPoly z p (W y) ∂μ) = (∫ y, K' y * innerPoly z p (W' y) ∂ν) := by
  induction p using AddMonoidAlgebra.induction_on with
  | hM u =>
    have e : (AddMonoidAlgebra.of ℤ (E (d+7))) (Multiplicative.ofAdd u) = mono u := rfl
    rw [e]
    simp only [innerPoly,evaluate_mono]
    exact ⟨(inner_moment hw u z).1,(inner_moment hw' u z).1,
      (inner_moment hw u z).2.trans (inner_moment hw' u z).2.symm⟩
  | hadd p q hp hq =>
    have h (w : Fin 8 → ℂˣ) : innerPoly z (p+q) w = innerPoly z p w + innerPoly z q w :=
      map_add _ _ _
    simp only [h,mul_add]
    exact ⟨hp.1.add hq.1,hp.2.1.add hq.2.1,(integral_add hp.1 hq.1).trans
      ((congrArg₂ (· + ·) hp.2.2 hq.2.2).trans (integral_add hp.2.1 hq.2.1).symm)⟩
  | hsmul a p hp =>
    have h (w : Fin 8 → ℂˣ) (b : ℂ) :
        b * innerPoly z (a • p) w = (a:ℂ) * (b * innerPoly z p w) := by
      unfold innerPoly
      rw [map_smul,zsmul_eq_mul,mul_left_comm]
    simp only [h,integral_const_mul,hp.2.2]
    exact ⟨hp.1.const_mul _,hp.2.1.const_mul _,trivial⟩

theorem inner_independent (hw : MonomialMoments μ W K) (hw' : MonomialMoments ν W' K')
    (H : List ℕ) (t₁ t₂ L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (z : Fin d → ℂˣ) :
    Integrable (fun y => K y * eightKernel H t₁ t₂ L n f z (W y)) μ ∧
    (∫ y, K y * eightKernel H t₁ t₂ L n f z (W y) ∂μ) =
      (∫ y, K' y * eightKernel H t₁ t₂ L n f z (W' y) ∂ν) := by
  have h := inner_polynomial_independent hw hw' z
    (rowPolynomial (appended H t₁ t₂ L) (d+7) n f)
  simp only [innerPoly,eight_evaluation H t₁ t₂ L n hn f] at h
  exact ⟨h.1,h.2.2⟩

theorem inner_average_independent (hw : MonomialMoments μ W K)
    (hw' : MonomialMoments ν W' K') (H : List ℕ) (t₁ t₂ L n : ℕ)
    (hn : 0 < n) (f : ℕ → ℕ) (z : Fin d → ℂˣ) :
    (∫ y, K y * averageKernel H t₁ t₂ L n f z (W y) ∂μ) =
      (∫ y, K' y * eightKernel H t₁ t₂ L n f z (W' y) ∂ν) := by
  let F (σ : ClusterPerm) (y : Ω) :=
    K y * eightKernel H t₁ t₂ L n f z (fun i => W y (clusterPerm σ i))
  have h (σ : ClusterPerm) : Integrable (F σ) μ ∧
      (∫ y, F σ y ∂μ) = (∫ y, K' y * eightKernel H t₁ t₂ L n f z (W' y) ∂ν) :=
    inner_independent (hw.reindex (clusterPerm σ)) hw' H t₁ t₂ L n hn f z
  have hf (y : Ω) : K y * averageKernel H t₁ t₂ L n f z (W y) =
      (1440:ℂ)⁻¹ * ∑ σ, F σ y := by
    unfold averageKernel F
    rw [mul_left_comm,Finset.mul_sum]
  simp only [hf,integral_const_mul]
  rw [integral_finset_sum _ (fun σ _ => (h σ).1)]
  simp_rw [fun σ => (h σ).2]
  rw [Finset.sum_const,Finset.card_univ,clusterPerm_card,nsmul_eq_mul]
  norm_num
  ring

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}

theorem peakIntegral_as_unaveraged (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ)
    (ρ : Fin 8 → ℂˣ) (hw' : MonomialMoments ν W' K') :
    peakIntegral ha hb A L n f z ρ =
      ∫ y, K' y * eightKernel A.H A.first A.second L n f z (W' y) ∂ν :=
  inner_average_independent (peak_contour_moments ha hb ρ) hw' A.H A.first A.second L n hn f z

theorem peakIntegral_independent (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ)
    (ρ σ : Fin 8 → ℂˣ) :
    peakIntegral ha hb A L n f z ρ = peakIntegral ha hb A L n f z σ := by
  have h := peak_contour_moments ha hb ρ
  rw [peakIntegral_as_unaveraged ha hb A L n hn f z ρ h,
    peakIntegral_as_unaveraged ha hb A L n hn f z σ h]

end Hopkins
