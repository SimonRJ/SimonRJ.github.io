import MomentJitter
import Mathlib.Tactic.IntervalCases

/-! The jittered moments are exactly finite averages of the interval
moments in TailDrop. This module derives the numerical inputs for the
Bernstein test from the bounds on the underlying discrete moments. -/
namespace RawMoments
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {ι : Type*} {M : ℕ → F}

/-- Gaussian comparison values at the nine orders in the certificate. -/
def reference : ℕ → F
  | 0 => 1
  | 2 => 1
  | 4 => 3
  | 6 => 15
  | 8 => 105
  | _ => 0

def tolerance : ℕ → F
  | 2 => 6/100000
  | 3 => 1/1000
  | 4 => 4/1000
  | 5 => 16/1000
  | 6 => 54/1000
  | 7 => 16/100
  | 8 => 103/100
  | _ => 0

theorem Jittered.errors (h : Jittered M) :
    ∀ j ≤ 8, |M j - reference j| ≤ tolerance j := by
  intro j hj
  interval_cases j
  · simp [reference,tolerance,h.zero]
  · simp [reference,tolerance,h.one]
  · apply abs_le.mpr
    change -(6/100000) ≤ M 2 - 1 ∧ M 2 - 1 ≤ 6/100000
    constructor <;> linarith only [h.two.1,h.two.2]
  · apply abs_le.mpr
    change -(1/1000) ≤ M 3 - 0 ∧ M 3 - 0 ≤ 1/1000
    constructor <;> linarith only [h.three.1,h.three.2]
  · apply abs_le.mpr
    change -(4/1000) ≤ M 4 - 3 ∧ M 4 - 3 ≤ 4/1000
    constructor <;> linarith only [h.four.1,h.four.2]
  · apply abs_le.mpr
    change -(16/1000) ≤ M 5 - 0 ∧ M 5 - 0 ≤ 16/1000
    constructor <;> linarith only [h.five.1,h.five.2]
  · apply abs_le.mpr
    change -(54/1000) ≤ M 6 - 15 ∧ M 6 - 15 ≤ 54/1000
    constructor <;> linarith only [h.six.1,h.six.2]
  · apply abs_le.mpr
    change -(16/100) ≤ M 7 - 0 ∧ M 7 - 0 ≤ 16/100
    constructor <;> linarith only [h.seven.1,h.seven.2]
  · apply abs_le.mpr
    change -(103/100) ≤ M 8 - 105 ∧ M 8 - 105 ≤ 103/100
    constructor <;> linarith only [h.eight.1,h.eight.2]

set_option maxHeartbeats 1800000 in
theorem cellFormula (x q : F) {n : ℕ} (hn : n ≤ 8) :
    TailDrop.intervalMoment (x-q) (x+q) n = jitter (fun k => x^k) q n := by
  interval_cases n <;>
    norm_num [TailDrop.intervalMoment,TailDrop.secant,jitter,combine,uniform,
      sum_range_succ,Nat.choose] <;> ring

def cells (S : Finset ι) (p X : ι → F) (q : F) (n : ℕ) :=
  ∑ i ∈ S, p i * TailDrop.intervalMoment (X i - q) (X i + q) n

theorem cells_eq (S : Finset ι) (p X : ι → F) (q : F) {n : ℕ} (hn : n ≤ 8) :
    cells S p X q n = jitter (moment S p X) q n := by
  simp only [cells,cellFormula _ _ hn,jitter,combine,moment,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem cellErrors {S : Finset ι} {p X : ι → F} (h : Standard (moment S p X))
    {σ : F} (hs : 38 ≤ σ) :
    ∀ j ≤ 8, |cells S p X (1/(2*σ)) j - reference j| ≤ tolerance j := by
  intro j hj
  rw [cells_eq _ _ _ _ hj]
  exact (h.smooth hs).errors j hj

theorem mixtureErrors {κ : Type*} {S : Finset ι} {p X : ι → F}
    {T : Finset κ} {mass Z : κ → F} {m : F}
    (h : Standard (moment S p X)) {σ : F} (hs : 38 ≤ σ)
    (agree : ∀ j ≤ 8, TailDrop.moments T mass Z m j = cells S p X (1/(2*σ)) j) :
    ∀ j ≤ 8, |TailDrop.moments T mass Z m j - reference j| ≤ tolerance j := by
  intro j hj
  rw [agree j hj]
  exact cellErrors h hs j hj

#print axioms Jittered.errors
#print axioms cellErrors
#print axioms mixtureErrors
end RawMoments
