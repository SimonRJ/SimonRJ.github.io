import OPAC016
import Assemble

/-!
Instantiating the earlier abstract removal scheme with the permutation rows.
The theorem here is conditional. The finite tests and the analytic comparisons
in its hypotheses still need independent proofs.
-/
namespace Valley
open Finset FinalCut Through32 Uniform EffectiveCut
noncomputable section
set_option maxHeartbeats 1500000

/-- The size-r block of multiplicity s, in the original unshifted degrees. -/
def rectangle : AllBands.Rows :=
  fun r s => hookRow (r*s-1) (fun d => if d=r then s else 0)

def restrict (m : ℕ → ℕ) (A : Finset ℕ) : ℕ → ℕ :=
  fun r => if r∈A then m r else 0

/-- A failure is tested only for nonempty partitions with exactly this active set. -/
def Fails (m : ℕ → ℕ) (A : Finset ℕ) : Prop :=
  (∀ r ∈ A, 0<r ∧ 0<m r) ∧
  ∃ n, mass m A=n+1 ∧ Partition n (restrict m A) ∧
    ¬ Band.Unimodal (hookRow n (restrict m A))

theorem localFailure (m m' : ℕ → ℕ) (A : Finset ℕ)
    (eq : ∀ r ∈ A, m r=m' r) (bad : Fails m A) : Fails m' A := by
  have e : restrict m A = restrict m' A := by
    funext r
    unfold restrict
    split
    · exact eq r ‹_›
    rfl
  have w : mass m A = mass m' A := by
    apply sum_congr rfl
    intro r hr
    rw [eq r hr]
  obtain ⟨pos,n,h,p,no⟩ := bad
  refine ⟨fun r hr => ⟨(pos r hr).1,?_⟩,n,w.symm.trans h,?_,?_⟩
  · rw [←eq r hr]
    exact (pos r hr).2
  · rwa [←e]
  rwa [←e]

def active (n : ℕ) (m : ℕ → ℕ) := (range (n+2)).filter (fun r => 0<m r)

theorem active_support {n : ℕ} {m : ℕ → ℕ} (p : Partition n m) :
    restrict m (active n m) = m := by
  funext r
  unfold restrict active
  split
  · rfl
  rename_i h
  simp only [mem_filter,mem_range] at h
  by_cases t : n+1<r
  · exact (p.2.1 r t).symm
  omega

theorem active_weight {n : ℕ} {m : ℕ → ℕ} (p : Partition n m) :
    mass m (active n m)=n+1 := by
  apply Eq.trans _ p.2.2
  apply sum_subset (filter_subset _ _)
  intro r hr out
  have t : m r=0 := by
    simp only [active,mem_filter] at out
    by_contra! ne
    exact out ⟨hr,by omega⟩
  simp [t]

theorem problem_iff_no_failures : Problem ↔ ∀ m A, ¬ Fails m A := by
  constructor
  · intro h m A bad
    obtain ⟨_,n,_,p,no⟩ := bad
    exact no (h _ _ p)
  intro h n m p
  by_contra! no
  refine h m (active n m) ⟨?_,n,active_weight p,?_,?_⟩
  · intro r hr
    have z := (mem_filter.mp hr).2
    refine ⟨?_,z⟩
    by_contra! b
    rw [show r=0 by omega,p.1] at z
    omega
  · rwa [active_support p]
  rwa [active_support p]

/-- A genuinely finite family of directly stated permutation tests. -/
def BoundedTest (N : ℕ) : Prop :=
  ∀ v : Fin N → Fin N, ∀ B ⊆ range N,
    mass (extend v) B < N → ¬ Fails (extend v) B

theorem finite_iff {S K : ℕ}
    (rules : ∀ m, Rules S K rectangle m (Fails m)) :
    Problem ↔ BoundedTest (cutoff S K) := by
  constructor
  · intro h v B _ _
    exact problem_iff_no_failures.mp h _ _
  intro test
  exact problem_iff_no_failures.mpr (finiteDomain rules localFailure test)

theorem reduceOriginal (L : ℕ) (hl : 100 ≤ L) (K : ℕ)
    (center : AllBands.Inputs rectangle)
    (outer : ExteriorInputs rectangle L (fixedLimit L))
    (shorter : ∀ r s, 13 ≤ r → r ≤ 15 → 2 ≤ s → Required rectangle r s)
    (sixteen : ∀ s, 2 ≤ s → Edge16Input rectangle s)
    (fixed : ∀ r s, 17 ≤ r → fixedLimit r ≤ s → Required rectangle r s)
    (conditions : ∀ m, Conditions (fixedLimit L) K rectangle m (Fails m))
    (tests : BoundedTest (cutoff (fixedLimit L) K)) : Problem := by
  apply problem_iff_no_failures.mpr
  exact Assemble.reduce L hl K rectangle center outer shorter sixteen fixed
    Fails conditions localFailure tests

#print axioms localFailure
#print axioms active_weight
#print axioms problem_iff_no_failures
#print axioms finite_iff
#print axioms reduceOriginal
end
end Valley
