import EffectiveCut

/-! Connecting the new block checks to the original central and exterior ranges.
This is conditional on the numerical inequalities in More and the earlier work. -/
namespace Through40
open AllBands Through32

def End13 (m : Rows) (r s : ℕ) : Prop :=
  (∀ k, 2*s ≤ k → k < 13*s → minor (m r s) k) ∧
  (∀ k, rightStart r s ≤ k → k < 13*s → minor (m r s) (r*s-1-k))

structure More (m : Rows) : Prop where
  prior : Inputs32 m
  earlier : Finite4096 m
  sixteen : ∀ s, 2 ≤ s → EffectiveCut.Edge16Input m s
  extra : ∀ r s, 17 ≤ r → r ≤ 186 → 33 ≤ s → 4096 < r*s →
    s ≤ 6144 / r → Required m r s
  points : ∀ r s, 154 ≤ r → r ≤ 4095 → 33 ≤ s → s ≤ 40 → End13 m r s
  wide : ∀ r s, 4096 ≤ r → 33 ≤ s → s ≤ 40 → End13 m r s
  smooth : ∀ r s, 154 ≤ r → 33 ≤ s → s ≤ 40 →
    ∀ i, 13*s ≤ min i (r*s-1-i) → minor (m r s) i

variable {m : Rows}
theorem join (h : More m) (r s : ℕ) (hr : 154 ≤ r) (hs : 33 ≤ s) (up : s ≤ 40) :
    Required m r s := by
  have x : End13 m r s := by
    by_cases a : r ≤ 4095
    · exact h.points r s hr a hs up
    exact h.wide r s (by omega) hs up
  intro i lo hi
  by_cases a : i < 13*s
  · exact x.1 i lo a
  by_cases b : r*s-1-i < 13*s
  · have t := x.2 (r*s-1-i) (by omega) b
    rwa [show r*s-1-(r*s-1-i)=i by omega] at t
  exact h.smooth r s hr hs up i (by omega)

theorem coverBlocks (h : More m) (r s : ℕ) (hr : 16 ≤ r) (hs : 2 ≤ s)
    (caseBound : r = 16 ∨ s ≤ 40 ∨ r*s ≤ 6144) : Required m r s := by
  by_cases a : r = 16
  · subst r
    exact Length16.original m s hs (h.sixteen s hs)
  by_cases b : s ≤ 32 ∨ r*s ≤ 4096
  · exact Through32.blocks h.prior h.earlier r s hr hs b
  by_cases c : r*s ≤ 6144
  · have u := Nat.mul_le_mul_left r (show 33 ≤ s by omega)
    apply h.extra r s (by omega) (by omega) (by omega) (by omega)
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]
    exact c
  have z : s ≤ 40 := by omega
  have u := Nat.mul_le_mul_left r z
  exact join h r s (by omega) (by omega) z

/-- Necessary conditions for an unproved minor, given the preceding tests. -/
theorem residual (h : More m) (center : AllBands.Inputs m) (r s i : ℕ)
    (hr : 16 ≤ r) (hs : 2 ≤ s) (left : 2*s ≤ i) (right : i+rightStart r s < r*s)
    (bad : ¬ minor (m r s) i) :
    17 ≤ r ∧ 41 ≤ s ∧ 6144 < r*s ∧ (2*i+s < r*s ∨ r*s+s < 2*i) := by
  have k : ¬(r=16 ∨ s ≤ 40 ∨ r*s ≤ 6144) :=
    fun z => bad (coverBlocks h r s hr hs z i left right)
  have q := cover center r s hr hs
  refine ⟨by omega,by omega,by omega,?_⟩
  by_contra u
  exact bad (le_of_lt (q i (by omega) (by omega)))

#print axioms join
#print axioms coverBlocks
#print axioms residual
end Through40
