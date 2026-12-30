import AsymptoticDivisor
import Divisor
import Hopkins.PartitionBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Leading term of the summatory divisor function

The finite hyperbola identity is an exact infinite sum of triangular
numbers because the extra summands vanish. Dividing by the triangular
number at n gives a summable majorant 2/k². Tannery's theorem and the
Basel sum evaluate the limit without a partition asymptotic.
-/

noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Limit
open Moment

theorem divisor_limit_of_basel
    (basel : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 6)) :
    Tendsto (fun n : ℕ => (total n Moment.sigma : ℝ) / Moment.tri n) atTop (𝓝 (alpha ^ 2)) := by
  have d : Summable (fun k : ℕ => 2 * (1 / (k:ℝ)^2)) :=
    basel.summable.mul_left 2
  have h := tendsto_tsum_of_dominated_convergence (f:=triRatio)
    (g:=fun k : ℕ => 1 / (k:ℝ)^2) (𝓕:=atTop) d triRatio_limit
    (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using triRatio_bound hn)
  rw [basel.tsum_eq] at h
  simp_rw [divisor_tsum]
  rw [alpha,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  exact h

end OPAC038.Limit
