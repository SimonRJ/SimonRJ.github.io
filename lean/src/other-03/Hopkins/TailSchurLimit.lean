import Hopkins.TailSchur
import Hopkins.SaddlePrefactor
import Hopkins.GaussianMass

/-!
# Local limits of the exact Schur factors and colliding determinants

Only first-order differences enter the double Vandermonde. We work with
node differences instead of dividing by angular coordinates, which also
keeps the limit valid when two scaled coordinates coincide.
-/
noncomputable section
namespace Hopkins
open Finset Filter Topology PowerSeries
open scoped ComplexConjugate

variable {d e : ℕ} {ι : Type*} {l : Filter ι}

theorem one_row_continuous_limit {x : ι → Fin d → ℂ} {y : Fin d → ℂ}
    (hx : ∀ j, Tendsto (fun n => x n j) l (𝓝 (y j))) (k : ℕ) :
    Tendsto (fun n => oneRowSchur (x n) k) l (𝓝 (oneRowSchur y k)) := by
  suffices h : ∀ s : Finset (Fin d), ∀ m : ℕ,
      Tendsto (fun n => coeff ℂ m (∏ i ∈ s, tailGeo (x n i)))
        l (𝓝 (coeff ℂ m (∏ i ∈ s, tailGeo (y i)))) from h univ k
  intro s
  induction s using Finset.induction_on with
  | empty => intro m; simpa only [prod_empty] using
      (tendsto_const_nhds (x := coeff ℂ m (1:PowerSeries ℂ)) (f := l))
  | @insert a s hs ih =>
    intro m
    simp only [prod_insert hs,coeff_mul,tailGeo,coeff_mk]
    apply tendsto_finset_sum
    intro p _
    exact ((hx a).pow p.1).mul (ih p.2)

theorem one_row_reciprocal_limit {x : ι → Fin d → ℂˣ} {y : Fin d → ℂ}
    (hx : ∀ j, Tendsto (fun n => (x n j:ℂ)) l (𝓝 (y j))) (hy : ∀ j, y j ≠ 0) (k : ℕ) :
    Tendsto (fun n => oneRowSchur (fun j => (x n j:ℂ)⁻¹) k)
      l (𝓝 (oneRowSchur (fun j => (y j)⁻¹) k)) :=
  one_row_continuous_limit (fun i => (hx i).inv₀ (hy i)) k

theorem local_cross_limit {x : ι → Fin d → ℂˣ} {y : ι → Fin e → ℂˣ}
    {a : Fin d → ℂ} {b : Fin e → ℂ}
    (hx : ∀ j, Tendsto (fun n => (x n j:ℂ)) l (𝓝 (a j))) (ha : ∀ j, a j ≠ 0)
    (hy : ∀ j, Tendsto (fun n => (y n j:ℂ)) l (𝓝 (b j))) :
    Tendsto (fun n => crossProduct (x n) (y n)) l (𝓝 (∏ i, ∏ j, (1-b j / a i))) := by
  rw [Finset.prod_comm]
  apply tendsto_finset_prod
  intro j _
  apply tendsto_finset_prod
  intro i _
  exact tendsto_const_nhds.sub ((hy j).div (hx i) (ha i))

def weylPair (a b : ℂ) : ℂ := (1-b/a)*(1-a/b)

theorem weyl_gaussian_product (w : Fin d → ℂˣ) :
    weylProduct w * weylProduct (invertedNodes w) =
      ∏ p ∈ gaussianPairs d, weylPair (w p.1) (w p.2) := by
  rw [weyl_earlier_product,weyl_earlier_product,← prod_mul_distrib,
    gaussianPairs,prod_filter,Fintype.prod_prod_type,prod_comm (s:=univ) (t:=univ)]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib,show Iio j = univ.filter (fun i => i < j) by ext; simp,prod_filter]
  refine prod_congr rfl fun i _ => ?_
  simp only [weylPair,invertedNodes,Units.val_inv_eq_inv_val,inv_div_inv]

theorem weylPair_scaled (a b : ℂˣ) (s : ℂ) :
    s^2 * weylPair (a:ℂ) b = -(s*((a:ℂ)-b))^2 / ((a:ℂ)*b) := by
  rw [weylPair]
  field_simp [Units.ne_zero]
  ring

theorem weylPair_scaled_limit {a b : ι → ℂˣ} {s : ι → ℂ} {z α : ℂ} {x y : ℝ}
    (ha : Tendsto (fun n => (a n:ℂ)) l (𝓝 z)) (hb : Tendsto (fun n => (b n:ℂ)) l (𝓝 z))
    (hz : z ≠ 0)
    (hd : Tendsto (fun n => s n*((a n:ℂ)-b n)) l (𝓝 (Complex.I * z * α * ((x-y:ℝ):ℂ)))) :
    Tendsto (fun n => s n^2 * weylPair (a n:ℂ) (b n:ℂ)) l
      (𝓝 (α^2 * (((x-y)^2:ℝ):ℂ))) := by
  have he : -(Complex.I * z * α * ((x-y:ℝ):ℂ))^2 / (z*z) = α^2 * (((x-y)^2:ℝ):ℂ) := by
    rw [mul_pow,mul_pow,mul_pow,Complex.I_sq,Complex.ofReal_pow]
    field_simp
    ring
  simp only [weylPair_scaled]
  rw [← he]
  exact (hd.pow 2).neg.div (ha.mul hb) (mul_ne_zero hz hz)

theorem weyl_scaled_limit {w : ι → Fin d → ℂˣ} {s : ι → ℂ} {z α : ℂ} {x : Fin d → ℝ}
    (hw : ∀ j, Tendsto (fun n => (w n j:ℂ)) l (𝓝 z)) (hz : z ≠ 0)
    (hd : ∀ i j, Tendsto (fun n => s n*((w n i:ℂ)-w n j)) l
      (𝓝 (Complex.I * z * α * ((x i-x j:ℝ):ℂ)))) :
    Tendsto (fun n => (s n^2)^(gaussianPairs d).card * (weylProduct (w n) *
      weylProduct (invertedNodes (w n)))) l
      (𝓝 ((α^2)^(gaussianPairs d).card * (gaussianVandermonde x:ℂ))) := by
  simp only [weyl_gaussian_product,gaussianVandermonde,Complex.ofReal_prod]
  simp only [← prod_const (s:=gaussianPairs d),← prod_mul_distrib]
  exact tendsto_finset_prod _ (fun p _ =>
    weylPair_scaled_limit (hw p.1) (hw p.2) hz (hd p.1 p.2))

end Hopkins
