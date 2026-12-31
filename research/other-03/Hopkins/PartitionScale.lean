import AsymptoticAbel
import AsymptoticCum
import AsymptoticScale
import AsymptoticSlope
import Hopkins.PartitionRatio
import Euler

/-! The local scale of the partition counts. Every statement comes from the
OPAC-038 files imported here. -/

noncomputable section
open Topology Filter Real
namespace OPAC038.Limit
open Singletons Moment

theorem first_bound (n : ℕ) : Moment.S n ≤ n * p n := by
  rw [Euler.euler, Moment.S]
  suffices h : ∀ m, total m (fun j => j * p (n-j)) ≤
      total m (fun j => Moment.sigma j * p (n-j)) from h n
  intro m
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [total, total]
    apply Nat.add_le_add ih
    apply Nat.mul_le_mul_right
    rw [Moment.sigma, total, Nat.mod_self, if_pos rfl]
    exact Nat.le_add_left _ _

theorem cumulative_exact (n k : ℕ) :
    k * Moment.cum n ≤ (k*(k+1)+n) * p n := by
  rw [add_mul]
  exact (cutoff_bound n k).trans (Nat.add_le_add_left (first_bound n) _)

end OPAC038.Limit
