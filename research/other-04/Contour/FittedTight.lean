import Contour.FittedPowers
import Contour.SpinTraceCost
import Contour.SpinDamping

/-! Uniform small relative errors for actual fitted powers. Enlarging
the disk once before choosing the threshold controls both the sum of
the individual perturbations and the full trace, without cancellation. -/
noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Finset Real
namespace Contour.Torus.Iterated.Fitted.Outside
open OPAC038 OPAC038.Torus OPAC038.Torus.Iterated OPAC038.Torus.Iterated.Fitted OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled

section
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] {s : FiniteSource ι κ} {R : ℝ}

/-- On the smaller disk all amplitude and width costs shrink linearly.
Bernoulli's inequality gives the same reduction for the exponential
costs even at the high frequencies. -/
theorem shrink_hierarchy (hR : 1 ≤ R) (h : s.Hierarchy (100*R)) :
    s.TightHierarchy R ∧ ∀ p, ∑ j, s.traceCost R p j ≤ 1/100 := by
  have nonneg : 0 ≤ R := by linarith
  have amp (j : ι) : 50*s.amplitude R j ≤ s.amplitude (100*R) j := by
    rw [FiniteSource.amplitude,FiniteSource.amplitude]
    linarith only [mul_le_mul_of_nonneg_left
      (show 50*(R+1) ≤ 100*R+1 by linarith only [hR]) (abs_nonneg (s.width j))]
  have aux (p : κ) (j : ι) :
      50*((s.frequency p:ℝ)*s.amplitude R j) ≤
        (s.frequency p:ℝ)*s.amplitude (100*R) j := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (amp j) (Nat.cast_nonneg _)
  constructor
  · refine ⟨nonneg,h.topZero,h.topPos,?_,h.before,h.depth,h.separated,?_,?_⟩
    · intro p
      linarith only [aux p s.top,h.topWidth p]
    · intro j hj
      linarith only [h.widths j hj,amp j,s.amplitude_nonneg nonneg j]
    · have b : 50*(∑ j ∈ univ.erase s.top, s.allowed R j) ≤
          ∑ j ∈ univ.erase s.top, s.allowed (100*R) j := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro j hj
        have neq := (mem_erase.mp hj).1
        rw [FiniteSource.allowed,FiniteSource.allowed]
        rw [← mul_assoc,← mul_div_assoc (50:ℝ) (12*s.amplitude R j), mul_left_comm (50:ℝ) 12]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (amp j) (by norm_num))
            (h.depth j neq).le)
          (div_nonneg (Nat.cast_nonneg _) (h.before j neq).le)
      linarith only [b,h.budget]
  · intro p
    have b : 50*(∑ j, s.traceCost R p j) ≤ ∑ j, s.traceCost (100*R) p j := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro j _
      let x := (s.frequency p:ℝ)*s.amplitude R j
      let y := (s.frequency p:ℝ)*s.amplitude (100*R) j
      have q : (50:ℝ)*x ≤ y := aux p j
      have z := one_add_mul_le_pow (show (-2:ℝ) ≤ exp x-1 by linarith [exp_pos x]) 50
      rw [add_sub_cancel,← Real.exp_nat_mul] at z
      norm_num only [Nat.cast_ofNat] at z
      have e : 50*(exp x - 1) ≤ exp y - 1 := by
        linarith only [z,Real.exp_le_exp.mpr q]
      rw [s.real_traceCost,s.real_traceCost,mul_left_comm (50:ℝ)]
      refine mul_le_mul_of_nonneg_left ?_
        (div_nonneg (s.weight_nonneg p j) (s.aligned_nonneg p))
      change 50*(3*(exp x-1)) ≤ 3*(exp y-1)
      linarith only [e]
    linarith only [b,h.trace p]
end

theorem fitted_trace_cost (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ p, ∑ j, (fittedSource a f).traceCost R p j ≤ 1/100 := by
  obtain ⟨m,hm⟩ := fitted_hierarchy (100*R) (by linarith)
  exact ⟨m,fun a h bd f hf reg => (shrink_hierarchy hR (hm a h bd f hf reg)).2⟩

theorem trace_cost_small {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ p, ∑ j, (fittedSource a f).traceCost R p j ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have np : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let L := (n:ℝ)*(R+1)+1
  have hL : 1 ≤ L := by unfold L; nlinarith
  obtain ⟨m,H⟩ := fitted_hierarchy L hL
  refine ⟨m,?_⟩
  intro a ha bd f hf reg p
  let s := fittedSource a f
  have h := H a ha bd f hf reg
  have b : (n:ℝ)*(∑ j, s.traceCost R p j) ≤ ∑ j, s.traceCost L p j := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    let x := (s.frequency p:ℝ)*s.amplitude R j
    let y := (s.frequency p:ℝ)*s.amplitude L j
    have q : (n:ℝ)*x ≤ y := by
      unfold x y FiniteSource.amplitude
      rw [mul_left_comm,mul_left_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (show (n:ℝ)*(R+1) ≤ L+1 by unfold L; linarith)
          (abs_nonneg _)) (Nat.cast_nonneg _)
    have z := one_add_mul_le_pow (show (-2:ℝ) ≤ exp x-1 by linarith [exp_pos x]) n
    rw [add_sub_cancel,← Real.exp_nat_mul] at z
    have e : (n:ℝ)*(exp x - 1) ≤ exp y - 1 := by
      linarith only [z,Real.exp_le_exp.mpr q]
    rw [s.real_traceCost,s.real_traceCost,mul_left_comm (n:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (s.weight_nonneg p j) (s.aligned_nonneg p))
    change (n:ℝ)*(3*(exp x-1)) ≤ 3*(exp y-1)
    linarith only [e]
  apply le_of_mul_le_mul_left _ np
  exact (b.trans (h.trace p)).trans (by linarith only [(div_lt_iff₀ he).mp hn])

theorem fitted_quiet {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → Cap (WindowLaw.rank a.row) a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ j : Fin a.tail.length, (fittedSource a f).width j.succ ≤ ε * laterDepth a j := by
  let L := 1/ε + 1
  have hL : 1 ≤ L := by unfold L; linarith only [show 0 < 1/ε by positivity]
  obtain ⟨m,H⟩ := fitted_hierarchy L hL
  refine ⟨m,?_⟩
  intro a ha bd f hf reg j
  have h := (H a ha bd f hf reg).widths j.succ (Fin.succ_ne_zero _)
  rw [FiniteSource.amplitude,depth_later] at h
  have w := abs_nonneg ((fittedSource a f).width j.succ)
  have u : 1/ε * |(fittedSource a f).width j.succ| ≤ laterDepth a j := by
    unfold L at h
    linarith only [h,w,later_pos a j]
  rw [one_div,inv_mul_le_iff₀ he] at u
  exact (le_abs_self _).trans u

theorem fitted_injective (a : Sample) (f : ℕ → ℕ) :
    Function.Injective (fittedSource a f).frequency :=
  fun _ _ h => Subtype.ext h

theorem fitted_column_cap {a : Sample} {f : ℕ → ℕ} (reg : Sweep.Regular (index a.u) a.M f)
    (p : ↥(powers a f)) : ((fittedSource a f).frequency p : ℝ) *
      (fittedSource a f).multiplicity p ≤ (cutoff (index a.u):ℝ) := by
  have v : Sweep.cycles f p.val ≤ f p.val := by
    unfold Sweep.cycles
    split <;> omega
  have b := reg.estimates.cap p.val
  have h : (p.val:ℝ) * Sweep.cycles f p.val ≤ (p.val:ℝ) * f p.val :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) (Nat.cast_nonneg _)
  refine (h.trans b).trans_eq ?_
  unfold cutoff factor
  push_cast
  ring

/- Frequency injectivity, the weighted cap, and positivity of the later
depths are discharged for the genuine active powers. The two local
hypotheses left are the single-trace fluctuation and its scale product. -/
end Contour.Torus.Iterated.Fitted.Outside

