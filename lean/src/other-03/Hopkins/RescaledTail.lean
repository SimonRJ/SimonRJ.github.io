import Hopkins.EightFactors

/-!
# Exact radial rescaling of the tail kernel

Here the trace denominators are introduced only under explicit nonvanishing
hypotheses at frequencies with positive multiplicity. The factorization in
EightFactors remains available without those hypotheses.
-/
noncomputable section
namespace Hopkins
open OPAC038
variable {d e : ℕ}

def scaled (c : ℂˣ) (z : Fin d → ℂˣ) (i : Fin d) : ℂˣ := c * z i

theorem tracePower_scaled (c : ℂˣ) (z : Fin d → ℂˣ) (k : ℕ) :
    tracePower (scaled c z) k = (c : ℂ)^k * tracePower z k := by
  simp only [tracePower,scaled,Units.val_mul,mul_pow,Finset.mul_sum]

theorem crossProduct_scaled (c : ℂˣ) (z : Fin d → ℂˣ) (w : Fin e → ℂˣ) :
    crossProduct z (scaled c w) = crossProduct (scaled c⁻¹ z) w := by
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp only [scaled,Units.val_mul,Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero]
  exact mul_comm _ _

theorem weylProduct_scaled (c : ℂˣ) (z : Fin d → ℂˣ) :
    weylProduct (scaled c z) = weylProduct z := by
  have he (i : ℕ) (hi : i < d) : coord (scaled c z) i = (c : ℂ) * coord z i := by
    simp [coord,hi,scaled]
  apply Finset.prod_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  apply Finset.prod_congr rfl
  intro i hi
  rw [he j h,he i ((Finset.mem_range.mp hi).trans h),mul_div_mul_left _ _ (Units.ne_zero c)]

theorem targetProduct_scaled (c : ℂˣ) (row : List ℕ) (z : Fin d → ℂˣ)
    (hl : row.length = d) :
    targetProduct row (scaled c z) = ((c : ℂ)^row.sum)⁻¹ * targetProduct row z := by
  have ht : (∑ i : Fin d, row[i.val]?.getD 0) = row.sum := by
    subst d
    rw [← List.sum_ofFn]
    have e : (fun i : Fin row.length => row[i.val]?.getD 0) = row.get := by
      funext i
      simp [List.getElem?_eq_getElem i.isLt]
    rw [e,List.ofFn_get]
  simp only [targetProduct,scaled,Character.target,Units.val_mul,mul_zpow,Finset.prod_mul_distrib,
    Int.ofNat_eq_coe,zpow_neg,zpow_natCast,Finset.prod_inv_distrib,
    Finset.prod_pow_eq_pow_sum,ht,mul_pow,mul_inv]

def corePowers (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) : ℂ :=
  ∏ k ∈ Finset.range n, tracePower z (k+1) ^ f (k+1)

def omitOnes (f : ℕ → ℕ) (D k : ℕ) := if k = 1 then f k - D else f k

theorem corePowers_ones (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (D : ℕ)
    (hD : D ≤ f 1) (z : Fin d → ℂˣ) :
    corePowers n f z = corePowers n (omitOnes f D) z * tracePower z 1 ^ D := by
  have h (k : ℕ) : tracePower z (k+1) ^ f (k+1) =
      tracePower z (k+1) ^ omitOnes f D (k+1) * (if k = 0 then tracePower z 1 ^ D else 1) := by
    cases k with
    | zero =>
      simp only [zero_add, omitOnes, if_true, ← pow_add, Nat.sub_add_cancel hD]
    | succ k => simp [omitOnes]
  unfold corePowers
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  simp [hn]

def traceCorrection (n : ℕ) (f : ℕ → ℕ) (y : Fin d → ℂˣ) (w : Fin e → ℂˣ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 + tracePower w (k+1) / tracePower y (k+1)) ^ f (k+1)

theorem corePowers_split (n : ℕ) (f : ℕ → ℕ) (c : ℂˣ) (z : Fin d → ℂˣ) (w : Fin e → ℂˣ)
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0) :
    (∏ k ∈ Finset.range n,
      (tracePower z (k+1) + tracePower (scaled c w) (k+1)) ^ f (k+1)) =
      corePowers n f z * traceCorrection n f (scaled c⁻¹ z) w := by
  unfold corePowers traceCorrection
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk => ?_
  by_cases hp : f (k+1) = 0
  · simp [hp]
  have hn := h (k+1) (Nat.succ_pos k) (Finset.mem_range.mp hk) hp
  rw [← mul_pow,tracePower_scaled,tracePower_scaled,Units.val_inv_eq_inv_val,inv_pow]
  congr 1
  field_simp [Units.ne_zero c,hn]
  exact mul_comm _ _

/-- With c the arithmetic mean of the core, scaling the eight tail nodes
by c leaves exactly the factor d^D, where d is the number of core nodes
and D is the degree consumed by the tail. -/
theorem eightKernel_centered (H : List ℕ) (t₁ t₂ L n : ℕ) (hL : 3 ≤ L) (hn : 0 < n)
    (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin 8 → ℂˣ) (c : ℂˣ)
    (hl : H.length = d) (hD : tailDegree t₁ t₂ L ≤ f 1)
    (hm : tracePower z 1 = (d : ℂ) * (c : ℂ))
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0) :
    eightKernel H t₁ t₂ L n f z (scaled c w) =
      (targetProduct H z * weylProduct z * corePowers n (omitOnes f (tailDegree t₁ t₂ L)) z) *
        ((d : ℂ) ^ tailDegree t₁ t₂ L * (targetProduct (tail t₁ t₂ L) w * weylProduct w) *
          traceCorrection n f (scaled c⁻¹ z) w * crossProduct (scaled c⁻¹ z) w) := by
  rw [eightKernel_split H t₁ t₂ L n f z _ hl,corePowers_split n f c z w h,
    targetProduct_scaled c _ w (tail_length _ _ _),tail_sum _ _ hL,weylProduct_scaled,
    crossProduct_scaled,corePowers_ones n hn f _ hD z,hm,mul_pow]
  field_simp [Units.ne_zero c]
  ring

end Hopkins
