import Hopkins.FrequencyGrid
import Hopkins.RadialIncrements

/-!
# Geometry and Fourier weights of the radial sampling nodes

The forty increments share a base point. An exponential grid makes the
frequency dependence a polynomial evaluation, exactly and at every
index. Neither an asymptotic replacement nor an angular approximation
enters the formula.
-/
noncomputable section
namespace Hopkins

def freqBase (M : ℕ) (ζ : ℂ) : ℂ := (((1-2/(M:ℝ)^20:ℝ):ℂ)*ζ)

def freqNode (M : ℕ) (ζ : ℂ) (j : Fin 40) : ℂ :=
  freqBase M ζ * ((Real.exp (-((j.val:ℝ)+1)/(655360*(M:ℝ)^20)) : ℝ):ℂ)

def freqWeight (M : ℕ) (ζ : ℂ) (j : Fin 40) :=
  pointWeight (freqNode M ζ j) (freqBase M ζ)

def frequencyVector {M : ℕ} (a b : Grid M) (j : Fin 40) : ℝ :=
  ((a j).val:ℝ) - ((b j).val:ℝ)

theorem frequencyVector_norm {M : ℕ} {a b : Grid M} (hne : a ≠ b) :
    1 ≤ ‖frequencyVector a b‖ := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hd : (a j).val ≠ (b j).val := fun h => hj (Fin.ext h)
  refine le_trans ?_ (norm_le_pi_norm (frequencyVector a b) j)
  rw [Real.norm_eq_abs,frequencyVector]
  rcases lt_or_gt_of_ne hd with h|h
  · have he : ((a j).val:ℝ) + 1 ≤ (b j).val := by exact_mod_cast h
    exact le_trans (by linarith only [he]) (neg_le_abs _)
  · have he : ((b j).val:ℝ) + 1 ≤ (a j).val := by exact_mod_cast h
    exact le_trans (by linarith only [he]) (le_abs_self _)

theorem freqBase_radius {M : ℕ} {ζ : ℂ} (hM : 2 ≤ M) (hζ : ‖ζ‖ = 1) :
    ‖freqBase M ζ‖ = 1 - 2/(M:ℝ)^20 := by
  have ht : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hm := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht
  have h : (2:ℝ) ≤ (M:ℝ)^20 := by
    exact le_trans (by norm_num : (2:ℝ) ≤ 2^20)
      (pow_le_pow_left₀ (by norm_num) ht 20)
  have hn : 0 ≤ 1 - 2/(M:ℝ)^20 :=
    sub_nonneg.mpr ((div_le_one (by positivity : 0 < (M:ℝ)^20)).mpr h)
  rw [freqBase,norm_mul,hζ,mul_one,Complex.norm_real,Real.norm_of_nonneg hn]

theorem freqBase_norm {M : ℕ} {ζ : ℂ} (hM : 2 ≤ M) (hζ : ‖ζ‖ = 1) :
    ‖freqBase M ζ‖ < 1 := by
  have h : 0 < M := by omega
  rw [freqBase_radius hM hζ]
  exact sub_lt_self _ (by positivity)

private theorem exponent_le_one (M : ℕ) (j : Fin 40) :
    Real.exp (-((j.val:ℝ)+1)/(655360*(M:ℝ)^20)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem freqNode_norm {M : ℕ} {ζ : ℂ} (hM : 2 ≤ M) (hζ : ‖ζ‖ = 1) (j : Fin 40) :
    ‖freqNode M ζ j‖ < 1 := by
  rw [freqNode,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_right (norm_nonneg _) (exponent_le_one M j)).trans_lt
    (freqBase_norm hM hζ)

theorem freqNode_dist {M : ℕ} {ζ : ℂ} (hM : 2 ≤ M) (hζ : ‖ζ‖ = 1) (j : Fin 40) :
    ‖freqNode M ζ j - freqBase M ζ‖ ≤ (1/(M:ℝ)^20)/16384 := by
  let x := -((j.val:ℝ)+1)/(655360*(M:ℝ)^20)
  have he : freqNode M ζ j - freqBase M ζ =
      freqBase M ζ * ((Real.exp x - 1:ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,mul_sub,mul_one]
    rfl
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos
    (sub_nonpos.mpr (exponent_le_one M j))]
  refine (mul_le_of_le_one_left (neg_nonneg.mpr (sub_nonpos.mpr (exponent_le_one M j)))
    (freqBase_norm hM hζ).le).trans ?_
  have hm : 0 < M := by omega
  have hj : (j.val:ℝ)+1 ≤ 40 := by exact_mod_cast j.isLt
  apply le_trans (show -(Real.exp x - 1) ≤ -x by linarith only [Real.add_one_le_exp x])
  unfold x
  rw [neg_div,neg_neg,div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (M:ℝ)^20)]

private theorem node_pow_identity (M : ℕ) (j : Fin 40) (k : ℕ) :
    Real.exp (-((j.val:ℝ)+1)/(655360*(M:ℝ)^20)) ^ k =
      Real.exp (-((k:ℝ)/(M:ℝ)^20)/655360)^(j.val+1) := by
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem freqWeight_eq (M : ℕ) (ζ : ℂ) (j : Fin 40) (k : ℕ) :
    freqWeight M ζ j k = (1-2/(M:ℝ)^20)^k * (ζ^k).re / k *
      (Real.exp (-((k:ℝ)/(M:ℝ)^20)/655360)^(j.val+1)-1) := by
  rw [freqWeight,pointWeight,freqNode,mul_pow,← Complex.ofReal_pow,node_pow_identity,
    Complex.sub_re,Complex.re_mul_ofReal,freqBase,mul_pow,← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
  ring

theorem freqWeight_formula {M : ℕ} (ζ : ℂ) (a b : Grid M) (k : ℕ) :
    gridWeight M (freqWeight M ζ) a b k =
      ((M:ℝ)^11/40) * (1-2/(M:ℝ)^20)^k * (ζ^k).re / k *
        (∑ j : Fin 40, frequencyVector a b j *
          (Real.exp (-((k:ℝ)/(M:ℝ)^20)/655360)^(j.val+1)-1)) := by
  rw [gridWeight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [freqWeight_eq,frequencyVector]
  ring

end Hopkins
