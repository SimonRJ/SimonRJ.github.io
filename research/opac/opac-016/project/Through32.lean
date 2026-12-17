import AllBands
import Exterior

/-!
All tests use original hook degrees. A reversed index k corresponds to
index rs-1-k. At the right endpoint, the lowest included reversed index
is s+2 for odd lengths, and 2s for even lengths.
-/

namespace Through32
open AllBands

def rightStart (r s : ℕ) := if r%2 = 1 then s+2 else 2*s

def minor (v : ℕ → ℤ) (i : ℕ) : Prop := v (i-1)*v (i+1) ≤ v i*v i

def Required (m : Rows) (r s : ℕ) : Prop :=
  ∀ i, 2*s ≤ i → i+rightStart r s < r*s → minor (m r s) i

def Ends (m : Rows) (r s : ℕ) : Prop :=
  (∀ k, 2*s ≤ k → k < 12*s → minor (m r s) k) ∧
  (∀ k, rightStart r s ≤ k → k < 12*s → minor (m r s) (r*s-1-k))

theorem joinEnds {m : Rows} {r s : ℕ} (h : Ends m r s)
    (interior : ∀ i, 12*s ≤ min i (r*s-1-i) → minor (m r s) i) : Required m r s := by
  intro i a b
  by_cases first : i < 12*s
  · exact h.1 i a first
  by_cases last : r*s-1-i < 12*s
  · have q := h.2 (r*s-1-i) (by omega) last
    rwa [show r*s-1-(r*s-1-i)=i by omega] at q
  exact interior i (by omega)

/-- Expressing the same test in shifted support coordinates. -/
def width (r s : ℕ) := if r%2 = 1 then (r-3)*s else (r-4)*s+1

theorem originalIndex (r s j : ℕ) (hr : 16 ≤ r) (hs : 2 ≤ s) :
    (1 ≤ j ∧ j+r%2 < width r s) ↔
    (2*s ≤ 2*s-1+j ∧ 2*s-1+j+rightStart r s < r*s) := by
  unfold width rightStart
  have a : 4*s ≤ r*s := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul, Nat.sub_mul]
  split <;> omega

theorem shifted {m : Rows} {r s : ℕ} (hr : 16 ≤ r) (hs : 2 ≤ s)
    (h : Required m r s) (j : ℕ) (lo : 1 ≤ j) (hi : j+r%2 < width r s) :
    minor (m r s) (2*s-1+j) := by
  obtain ⟨a,b⟩ := (originalIndex r s j hr hs).mp ⟨lo,hi⟩
  exact h _ a b

structure Inputs32 (m : Rows) : Prop where
  prior : ∀ r s, 16 ≤ r → 2 ≤ s → s ≤ 12 → Required m r s
  direct : ∀ r s, 16 ≤ r → r ≤ 63 → 13 ≤ s → s ≤ 32 → Required m r s
  points : ∀ r s, 64 ≤ r → r ≤ 2559 → 13 ≤ s → s ≤ 32 → Ends m r s
  dyadic : ∀ r s, 2560 ≤ r → 13 ≤ s → s ≤ 32 → Ends m r s
  smooth : ∀ r s, 64 ≤ r → 13 ≤ s → s ≤ 32 →
    ∀ i, 12*s ≤ min i (r*s-1-i) → minor (m r s) i

theorem through32 {m : Rows} (p : Inputs32 m) (r s : ℕ) (hr : 16 ≤ r) (hs : 2 ≤ s)
    (ht : s ≤ 32) : Required m r s := by
  by_cases low : s ≤ 12
  · exact p.prior r s hr hs low
  by_cases small : r ≤ 63
  · exact p.direct r s hr small (by omega) ht
  refine joinEnds ?_ (p.smooth r s (by omega) (by omega) ht)
  by_cases point : r ≤ 2559
  · exact p.points r s (by omega) point (by omega) ht
  exact p.dyadic r s (by omega) (by omega) ht

#print axioms joinEnds
#print axioms originalIndex
#print axioms shifted
#print axioms through32
end Through32

namespace Through32
open AllBands

/-- The exact full-row computation is needed only at lengths 16 through 124. -/
def Finite4096 (m : Rows) : Prop :=
  ∀ r s, 16 ≤ r → r ≤ 124 → 33 ≤ s → s ≤ 4096 / r → Required m r s

theorem blocks {m : Rows} (h : Inputs32 m) (extra : Finite4096 m)
    (r s : ℕ) (hr : 16 ≤ r) (hs : 2 ≤ s) (caseBound : s ≤ 32 ∨ r*s ≤ 4096) :
    Required m r s := by
  by_cases ht : s ≤ 32
  · exact through32 h r s hr hs ht
  have tot := caseBound.resolve_left ht
  have small := Nat.mul_le_mul_left r (show 33 ≤ s by omega)
  apply extra r s hr (by omega) (by omega)
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
  exact tot

/-- If a coefficient comparison remains unresolved, record the restrictions on
    its original index, without assuming a solution of the reduction theorem. -/
theorem residual {m : Rows} (h : Inputs32 m) (extra : Finite4096 m)
    (central : Inputs m) (r s i : ℕ) (hr : 16 ≤ r) (hs : 2 ≤ s)
    (left : 2*s ≤ i) (right : i+rightStart r s < r*s)
    (bad : ¬ minor (m r s) i) :
    33 ≤ s ∧ 4096 < r*s ∧ (2*i+s < r*s ∨ r*s+s < 2*i) := by
  have a : ¬(s ≤ 32 ∨ r*s ≤ 4096) := fun b => bad (blocks h extra r s hr hs b i left right)
  have b := cover central r s hr hs
  refine ⟨by omega,by omega,?_⟩
  by_contra ht
  exact bad (le_of_lt (b i (by omega) (by omega)))

#print axioms blocks
#print axioms residual
end Through32
