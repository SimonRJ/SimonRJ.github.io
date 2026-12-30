import Contour.SparseComparison
import TwoStage

/-!
# The actual density, for any pair of lists differing on a subset

No logarithm of a possibly zero trace is taken. The square root of the
paid low product is taken by positivity. The touched top factor is
cancelled only after dealing with its zero set.
-/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real
namespace Contour.Torus.Iterated.Bands
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated
open Tilt Tilt.Sweep Tilt.Growth Shift WindowLaw Character Reflection EqualBlock

variable {r K : ℕ} {ρ σ : Radii} {x y : T r} {f : ℕ → ℕ}

def tracePart (ρ : Radii) (x : T r) (f : ℕ → ℕ) (K : ℕ) :=
  ∏ i ∈ range K, ‖S ρ (i+1:ℕ) x‖ ^ cycles f (i+1)

/-- A power with its Gaussian majorant at the reference size. -/
def softPower (x C : ℝ) (b : ℕ) : ℝ := C^b * exp ((b:ℝ)*(x^2-C^2)/(2*C^2))

theorem softPower_nonneg {x C : ℝ} (h : 0 ≤ C) (b : ℕ) : 0 ≤ softPower x C b :=
  mul_nonneg (pow_nonneg h _) (exp_pos _).le

theorem le_softPower {x C : ℝ} (hx : 0 ≤ x) (hC : 0 < C) (b : ℕ) :
    x^b ≤ softPower x C b := by
  have e : (b:ℝ)*(x^2-C^2)/(2*C^2) = b*((x^2/C^2-1)/2) := by
    rw [div_sub_one (pow_ne_zero 2 hC.ne'),div_div,mul_div_assoc,mul_comm (C^2)]
  rw [softPower,e,exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ hx
  rw [← div_le_iff₀' hC]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [← exp_nat_mul,div_pow,show ((2:ℕ):ℝ)*((x^2/C^2-1)/2) = x^2/C^2-1 by push_cast; ring]
  linarith only [add_one_le_exp (x^2/C^2-1)]

/-- The low powers with each factor replaced by its majorant. -/
def softPart (ρ : Radii) (x : T r) (f : ℕ → ℕ) (A : ℕ → ℂ) (K : ℕ) :=
  ∏ i ∈ range K, softPower ‖S ρ (i+1:ℕ) x‖ ‖A (i+1)‖ (cycles f (i+1))

theorem softPart_nonneg {A : ℕ → ℂ} : 0 ≤ softPart ρ x f A K :=
  prod_nonneg fun _ _ => softPower_nonneg (norm_nonneg _) _

theorem trace_le_soft {A : ℕ → ℂ} (h : ∀ i < K, cycles f (i+1) = 0 ∨ 0 < ‖A (i+1)‖) :
    tracePart ρ x f K ≤ softPart ρ x f A K := by
  refine prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _) fun i hi => ?_
  rcases h i (mem_range.mp hi) with z|z
  · simp [z,softPower]
  · exact le_softPower (norm_nonneg _) z _

theorem trace_formula (hk : 1 ≤ K) :
    tracePart ρ x f K = ‖S ρ 1 x‖ ^ (f 1 - 1) * ‖highProduct ρ f (K-1) x‖ := by
  have q : tracePart ρ x f K = ∏ i ∈ Ico 1 (K+1), ‖S ρ (i:ℤ) x‖ ^ cycles f i := by
    rw [prod_Ico_eq_prod_range,Nat.add_sub_cancel]
    simp only [tracePart,add_comm 1]
  rw [q,trace_range,show K-1+2=K+1 by omega,
    ← prod_Ico_consecutive _ (by decide : 1 ≤ 2) (by omega : 2 ≤ K+1),
    show Ico 1 2 = ({1} : Finset ℕ) by decide,prod_singleton]
  congr 1
  exact prod_congr rfl (fun k hk => by
      have h := (mem_Ico.mp hk).1
      simp [cycles,show k ≠ 1 by omega])

variable (a : Sample)
theorem sharp_rank : Cap (rank a.row) a.M := by
  have z : a.ks = 2^firstIndex a.M :: second a.M :: a.L := by
    simp [Sample.ks,Sample.tail,Sample.fittedPlan,plan,Heights.shape,Saddle.startBlock]
  rw [← a.len,z,List.sum_cons,List.sum_cons,← Nat.add_assoc]
  exact a.g.upper

theorem cutoff_pos : 1 ≤ standard a.M := by
  have mp : 0 < a.M := by have := big_M a.S;omega
  have z : 0 < standard a.M^5 := lt_of_lt_of_le (by positivity) (standard_range (big_M a.S)).1
  by_contra! c
  rw [show standard a.M = 0 by omega] at z
  norm_num at z

abbrev Rank := rank a.row
variable {a}
section recombine
variable {H : ℝ} {m : ℕ} {ρ : Radii} {x : T (Rank a)}
  (p : Frame a.M H m)

/-- The factors of the original integrand other than the trace powers. -/
def outsidePart (a : Sample) (ρ : Radii) (x : T (Rank a)) (z : ℂ) : ℝ :=
  ‖mon ρ (target a.row) x‖ * ‖discriminant ρ (reverseAll 0 a.ks) x‖ *
    ‖discriminant ρ (roots (Rank a)) x‖ * ‖z‖

def highBill := -((p.m:ℝ)*Saddle.startBlock a.M*H^2)/10737418240 +
        1/(rt a.M) + p.m*Saddle.startBlock a.M*H

end recombine

end Contour.Torus.Iterated.Bands
