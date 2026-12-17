import Allocation
import EvenBand

/-!
Use an allocation's exceptional occupancy to locate the two inward comparisons.
Here p = ns, c is twice the actual centre, and u is the exceptional occupancy.
-/
namespace EvenBand
open OddLayers Finset

theorem inwardPair (p u h : ℕ) (c : ℤ) (v : ZRow) (hc : Centered c v)
    (bounds : 2*(p:ℤ)-1-2*u ≤ c ∧ c ≤ 2*(p:ℤ)-1+2*u)
    (hu : u ≤ h) (hp : h < p) :
    v (↑(p-h-1 : ℕ)) ≤ v (↑(p-h : ℕ)) ∧
    v (↑(p+h : ℕ)) ≤ v (↑(p+h-1 : ℕ)) := by
  constructor
  · have h1 := hc.rises (↑(p-h-1 : ℕ)) (by omega)
    rwa [show (↑(p-h-1 : ℕ):ℤ)+1=↑(p-h : ℕ) by omega] at h1
  · have h2 := hc.falls (↑(p+h-1 : ℕ)) (by omega)
    rwa [show (↑(p+h-1 : ℕ):ℤ)+1=↑(p+h : ℕ) by omega] at h2

/-- An allocation with at most d exceptional copies per summand. -/
def Localized (p d : ℕ) (m : Row) : Prop :=
  ∃ (N : ℕ) (v : ℕ → ZRow) (w : ℕ → ℤ),
    (∀ i < N, 0 ≤ w i ∧ ∃ (u : ℕ) (c : ℤ), u ≤ d ∧ Centered c (v i) ∧
      2*(p:ℤ)-1-2*u ≤ c ∧ c ≤ 2*(p:ℤ)-1+2*u) ∧
    ∀ i : ℕ, m i = ∑ z ∈ range N, w z * v z i

theorem Localized.comparisons {p d : ℕ} {m : Row} (hm : Localized p d m)
    (h : ℕ) (hd : d ≤ h) (hp : h < p) :
    m (p-h-1) ≤ m (p-h) ∧ m (p+h) ≤ m (p+h-1) := by
  obtain ⟨N,v,w,terms,eq⟩ := hm
  constructor
  · rw [eq,eq]
    apply sum_le_sum
    intro z hz
    obtain ⟨hw,u,c,hu,hc,b⟩ := terms z (mem_range.mp hz)
    exact mul_le_mul_of_nonneg_left (inwardPair p u h c _ hc b (hu.trans hd) hp).1 hw
  · rw [eq,eq]
    apply sum_le_sum
    intro z hz
    obtain ⟨hw,u,c,hu,hc,b⟩ := terms z (mem_range.mp hz)
    exact mul_le_mul_of_nonneg_left (inwardPair p u h c _ hc b (hu.trans hd) hp).2 hw

/-- For the full-width band d = s there is no exceptional tail estimate. -/
theorem Localized.fullTurn {p s : ℕ} {m : Row} (hm : Localized p s m)
    (hs : s ≤ p) (support : ∀ i, 2*p ≤ i → m i = 0)
    (center : ∀ i, p ≤ i+s → i ≤ p+s → m (i-1)*m (i+1) < m i*m i) :
    Band.Unimodal m := by
  refine turn m p s hs ?_ support (fun h a b => (hm.comparisons h a b).1)
    (fun h a b => (hm.comparisons h a b).2) center
  obtain ⟨N,v,w,terms,eq⟩ := hm
  intro i
  rw [eq]
  apply sum_nonneg
  intro z hz
  obtain ⟨hw,_,_,_,hc,_⟩ := terms z (mem_range.mp hz)
  exact mul_nonneg hw (hc.nonneg _)

/-- When only the half-width central minors are available, comparisons are
needed solely in the intermediate range ceil(s/2) ≤ h < s. -/
theorem Localized.narrowTurn {p s : ℕ} {m : Row} (hm : Localized p s m)
    (hs : s ≤ p) (support : ∀ i, 2*p ≤ i → m i = 0)
    (middle : ∀ h, s ≤ 2*h → h < s →
      m (p-h-1) ≤ m (p-h) ∧ m (p+h) ≤ m (p+h-1))
    (center : ∀ i, 2*p ≤ 2*i+s → 2*i ≤ 2*p+s → m (i-1)*m (i+1) < m i*m i) :
    Band.Unimodal m := by
  have outer : ∀ h, s ≤ 2*h → h < p →
      m (p-h-1) ≤ m (p-h) ∧ m (p+h) ≤ m (p+h-1) := by
    intro h a b
    by_cases t : h < s
    · exact middle h a t
    exact hm.comparisons h (by omega) b
  refine halfBandTurn m p s hs ?_ support (fun h a b => (outer h a b).1)
    (fun h a b => (outer h a b).2) center
  obtain ⟨N,v,w,terms,eq⟩ := hm
  intro i
  rw [eq]
  apply sum_nonneg
  intro z hz
  obtain ⟨hw,_,_,_,hc,_⟩ := terms z (mem_range.mp hz)
  exact mul_nonneg hw (hc.nonneg _)

#print axioms inwardPair
#print axioms Localized.comparisons
#print axioms Localized.fullTurn
#print axioms Localized.narrowTurn
end EvenBand
