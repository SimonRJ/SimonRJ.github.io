import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Positivity of the Gaussian constants in the cluster calculation

Each squared difference is bounded by four times the sum of squares.
A single exponential-series term absorbs the product and leaves an
integrable Gaussian on the whole space. Strict positivity follows by
continuity at the configuration of distinct integer coordinates.
-/
noncomputable section
namespace Hopkins
open MeasureTheory Real Finset

def gaussianPairs (m : ℕ) := (univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2

def gaussianRadius {m : ℕ} (x : Fin m → ℝ) := ∑ i, x i ^ 2
def gaussianVandermonde {m : ℕ} (x : Fin m → ℝ) :=
  ∏ p ∈ gaussianPairs m, (x p.1 - x p.2)^2

def gaussianDensity {m : ℕ} (b : ℝ) (x : Fin m → ℝ) :=
  exp (-b * gaussianRadius x / 2) * gaussianVandermonde x

def gaussianMass (m : ℕ) := (∫ x : Fin m → ℝ, gaussianDensity 1 x) / (2*π) ^ m

variable {m : ℕ}

theorem gaussian_radius_nonneg (x : Fin m → ℝ) : 0 ≤ gaussianRadius x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem gaussian_vandermonde_nonneg (x : Fin m → ℝ) : 0 ≤ gaussianVandermonde x :=
  Finset.prod_nonneg (fun _ _ => sq_nonneg _)

theorem gaussian_vandermonde_continuous :
    Continuous (gaussianVandermonde (m := m)) :=
  continuous_finset_prod (gaussianPairs m) fun p _ => ((continuous_apply p.1).sub (continuous_apply p.2)).pow 2

theorem gaussian_radius_continuous :
    Continuous (gaussianRadius (m := m)) :=
  continuous_finset_sum _ fun _ _ => (continuous_apply _).pow 2

theorem gaussian_density_continuous (b : ℝ) :
    Continuous (gaussianDensity (m := m) b) :=
  ((continuous_const.mul gaussian_radius_continuous).div_const _).rexp.mul
    gaussian_vandermonde_continuous

theorem gaussian_density_nonneg (b : ℝ) (x : Fin m → ℝ) :
    0 ≤ gaussianDensity b x :=
  mul_nonneg (exp_pos _).le (gaussian_vandermonde_nonneg x)

theorem gaussian_vandermonde_bound (x : Fin m → ℝ) :
    gaussianVandermonde x ≤ (4 * gaussianRadius x) ^ (gaussianPairs m).card := by
  have hb (i : Fin m) : x i ^ 2 ≤ gaussianRadius x :=
    single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod (fun i _ => sq_nonneg _)
  intro p _
  nlinarith [hb p.1,hb p.2,sq_nonneg (x p.1 + x p.2)]

def gaussianBound (m : ℕ) (b : ℝ) :=
  (16/b)^(gaussianPairs m).card * ((gaussianPairs m).card.factorial : ℝ)

theorem gaussian_density_bound {b : ℝ} (hb : 0 < b) (x : Fin m → ℝ) :
    gaussianDensity b x ≤ gaussianBound m b * ∏ i, exp (-(b/4) * x i ^ 2) := by
  let d := (gaussianPairs m).card
  have hp : 0 ≤ b / 4 * gaussianRadius x :=
    mul_nonneg (by positivity) (gaussian_radius_nonneg x)
  have hf : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := (div_le_iff₀ hf).mp (pow_div_factorial_le_exp _ hp d)
  have he : 4 * gaussianRadius x = 16 / b * (b/4 * gaussianRadius x) := by
    field_simp
    ring
  have hj : -b * gaussianRadius x / 2 + b / 4 * gaussianRadius x =
      -(b/4) * gaussianRadius x := by ring
  rw [← Real.exp_sum,← Finset.mul_sum,← gaussianRadius]
  unfold gaussianDensity
  apply le_trans (mul_le_mul_of_nonneg_left (gaussian_vandermonde_bound x) (exp_pos _).le)
  rw [he, mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (pow_nonneg (by positivity : 0 ≤ 16/b) d)) (exp_pos _).le).trans_eq ?_
  rw [← hj, Real.exp_add]
  change _ = ((16/b)^d * (d.factorial : ℝ)) * _
  ring

theorem gaussian_density_integrable (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (gaussianDensity (m := m) b) := by
  have hi := Integrable.fintype_prod (f := fun (_ : Fin m) (t : ℝ) => exp (-(b/4)*t^2))
    (fun _ => integrable_exp_neg_mul_sq (by positivity : (0:ℝ) < b/4))
  apply (hi.const_mul (gaussianBound m b)).mono'
    (gaussian_density_continuous b).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (gaussian_density_nonneg _ _)]
  exact gaussian_density_bound hb x

theorem gaussian_density_integral_pos (m : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < ∫ x : Fin m → ℝ, gaussianDensity b x := by
  let y := fun i : Fin m => (i.val : ℝ)
  have hV : 0 < gaussianVandermonde y := by
    apply Finset.prod_pos
    intro p hp
    have hl : y p.1 < y p.2 := Nat.cast_lt.mpr (Finset.mem_filter.mp hp).2
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hl.ne)
  have hpos : 0 < gaussianDensity b y := mul_pos (exp_pos _) hV
  exact integral_pos_of_integrable_nonneg_nonzero (gaussian_density_continuous b)
    (gaussian_density_integrable m hb) (gaussian_density_nonneg b) hpos.ne'

theorem gaussian_mass_pos (m : ℕ) : 0 < gaussianMass m :=
  div_pos (gaussian_density_integral_pos m zero_lt_one) (by positivity)

theorem gaussian_mass_zero : gaussianMass 0 = 1 := by
  simp [gaussianMass, gaussianDensity, gaussianRadius, gaussianVandermonde, gaussianPairs,
    volume_pi, measureReal_def]


/-- The Gaussian constants after the permutation averages and the
balanced assignment counts for the two- and six-row clusters. -/
def twoSixGaussian : ℝ :=
  gaussianMass 1 ^ 2 * gaussianMass 3 ^ 2 / (Nat.factorial 3 : ℝ)^2

theorem twoSixGaussian_pos : 0 < twoSixGaussian :=
  div_pos (mul_pos (pow_pos (gaussian_mass_pos 1) 2) (pow_pos (gaussian_mass_pos 3) 2))
    (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) 2)

end Hopkins
