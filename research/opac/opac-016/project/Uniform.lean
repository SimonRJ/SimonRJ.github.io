import Through32
import Complete16
import GeneralEdge

namespace Uniform
open AllBands Through32

/-- A strict minor in either orientation. Coordinates are original degrees. -/
def test (m : Rows) (r s : ℕ) (flip : Bool) (n : ℕ) : Prop :=
  let i := if flip then r*s-1-n else n
  m r s (i-1)*m r s (i+1) < m r s i*m r s i

def oddReverse (r : ℕ) (flip : Bool) : Prop := flip = true ∧ r%2 = 1

/-- Separate proof obligations for Sections 7–15. The slot threshold may be
    unknown, but it must hold in both orientations with epsilon = 1/100. -/
structure ExteriorInputs (m : Rows) (L S : ℕ) : Prop where
  low : ∀ r s flip k, L ≤ r → S ≤ s → ¬oddReverse r flip →
    1 ≤ k → k < min r s / 50 → test m r s flip (2*s-1+k)
  stable : ∀ r s k, L ≤ r → S ≤ s → r%2 = 1 → 2 ≤ k → k < s →
    test m r s true (s+k)
  slot1 : ∀ r s k, L ≤ r → S ≤ s → r%2 = 1 → s ≤ k →
    2*(s+k)+s ≤ r*s → test m r s true (s+k)
  slot2 : ∀ r s flip k, L ≤ r → S ≤ s → ¬oddReverse r flip →
    min r s ≤ 100*k → 2*(2*s-1+k)+s ≤ r*s → test m r s flip (2*s-1+k)

theorem joinLow {m : Rows} {L S r s : ℕ} (h : ExteriorInputs m L S)
    (hl : 100 ≤ L) (hr : L ≤ r) (hs : S ≤ s) (flip : Bool)
    (normal : ¬oddReverse r flip) (n : ℕ) (beginning : 2*s ≤ n)
    (outside : 2*n+s ≤ r*s) : test m r s flip n := by
  let k := n-(2*s-1)
  have eq : 2*s-1+k=n := by unfold k; omega
  rw [← eq]
  by_cases small : k < min r s / 50
  · exact h.low r s flip k hr hs normal (by omega) small
  exact h.slot2 r s flip k hr hs normal (by omega) (by omega)

theorem joint {m : Rows} (center : Inputs m) {L S : ℕ} (h : ExteriorInputs m L S)
    (hl : 100 ≤ L) (hlS : L ≤ S) (r s : ℕ) (hr : L ≤ r) (hs : S ≤ s) : Required m r s := by
  intro i a b
  by_cases p : 2*i+s ≤ r*s
  · exact le_of_lt (joinLow h hl hr hs false (by simp [oddReverse]) i a p)
  by_cases q : 2*i ≤ r*s+s
  · exact le_of_lt (cover center r s (by omega) (by omega) i (by omega) q)
  let n := r*s-1-i
  have hn : 2*n+s ≤ r*s := by unfold n; omega
  suffices proof : test m r s true n by
    simp only [test, if_true] at proof
    rw [show r*s-1-n=i by unfold n; omega] at proof
    exact le_of_lt proof
  by_cases par : r%2 = 1
  · have f : s+2 ≤ n := by unfold n; simp [rightStart, par] at b; omega
    let k := n-s
    have hk : s+k=n := by unfold k; omega
    rw [←hk]
    by_cases x : k < s
    · exact h.stable r s k hr hs par (by omega) x
    exact h.slot1 r s k hr hs par (by omega) (by omega)
  exact joinLow h hl hr hs true (by simp [oddReverse,par]) n
    (by unfold n; simp [rightStart,par] at b; omega) hn

theorem finiteLengths {P : ℕ → ℕ → Prop} (n : ℕ) (fixed : ∀ r, 13 ≤ r →
    ∃ m, ∀ s, m ≤ s → P r s) :
    ∃ u, ∀ r, 13 ≤ r → r < n → ∀ s, u ≤ s → P r s := by
  induction n with
  | zero => exact ⟨0,fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    by_cases a : 13 ≤ n
    · obtain ⟨v,hv⟩ := fixed n a
      refine ⟨max u v,?_⟩
      intro r hr hn s hs
      by_cases b : r = n
      · subst r; exact hv s (by omega)
      exact hu r hr (by omega) s (by omega)
    exact ⟨u,fun _ h h' => by omega⟩

/-- The non-effective threshold transfer. The fixed-length premise includes
    the pointwise and moving-edge strictness from the mathematical notes. -/
theorem absoluteThreshold {m : Rows} (center : Inputs m)
    (asymptotic : ∃ L, 100 ≤ L ∧ ExteriorInputs m L L)
    (fixed : ∀ r, 13 ≤ r → ∃ t, ∀ s, t ≤ s → Required m r s) :
    ∃ S, ∀ r s, 13 ≤ r → S ≤ s → Required m r s := by
  obtain ⟨L,hl,input⟩ := asymptotic
  obtain ⟨u,hu⟩ := finiteLengths (P := Required m) L fixed
  refine ⟨max u L,?_⟩
  intro r s hr hs
  by_cases h : r < L
  · exact hu r hr h s (by omega)
  exact joint center input hl (le_refl L) r s (by omega) (by omega)

#print axioms joinLow
#print axioms joint
#print axioms finiteLengths
#print axioms absoluteThreshold
end Uniform
