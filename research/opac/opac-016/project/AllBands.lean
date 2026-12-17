import Allocation
import EvenCenter
import Addition

namespace AllBands

abbrev Rows := ℕ → ℕ → ℕ → ℤ

/-- The original coefficient indexing, before the initial zero entries are removed. -/
def Central (m : Rows) (r s : ℕ) : Prop :=
  ∀ i, r*s ≤ 2*i+s → 2*i ≤ r*s+s →
    m r s (i-1)*m r s (i+1) < m r s i*m r s i

/-- Evidence still required from the analytic and computational arguments. -/
structure Inputs (m : Rows) : Prop where
  finiteA : ∀ r s, 16 ≤ r → r ≤ 39 → 2 ≤ s → s ≤ 256 → Central m r s
  finiteB : ∀ r s, 40 ≤ r → r ≤ 255 → 2 ≤ s → s ≤ 12 → Central m r s
  smoothA : ∀ r s, 28 ≤ r → 13 ≤ s → s ≤ 2000 → Central m r s
  smoothB : ∀ r s, 63 ≤ r → 13 ≤ s → s ≤ 1024*r^3 → Central m r s
  integralA : ∀ r s, 16 ≤ r → r ≤ 39 → 256 ≤ s → Central m r s
  integralB : ∀ r s, 40 ≤ r → r ≤ 63 → 2000 ≤ s → Central m r s
  long : ∀ r s, 256 ≤ r → 2 ≤ s → Central m r s
  large : ∀ r s, 16 ≤ r → 1024*r^3 ≤ s → Central m r s

theorem cover {m : Rows} (h : Inputs m) (r s : ℕ) (hr : 16 ≤ r) (hs : 2 ≤ s) :
    Central m r s := by
  by_cases a : 256 ≤ r
  · exact h.long r s a hs
  by_cases b : r ≤ 39
  · by_cases c : s ≤ 256
    · exact h.finiteA r s hr b hs c
    exact h.integralA r s hr b (by omega)
  by_cases c : s ≤ 12
  · exact h.finiteB r s (by omega) (by omega) hs c
  by_cases d : s ≤ 2000
  · exact h.smoothA r s (by omega) (by omega) d
  by_cases e : r ≤ 63
  · exact h.integralB r s (by omega) e (by omega)
  by_cases f : s ≤ 1024*r^3
  · exact h.smoothB r s (by omega) (by omega) f
  exact h.large r s hr (by omega)

theorem oddTurn {m : Rows} (h : Inputs m) (k s : ℕ) (hk : 8 ≤ k) (hs : 2 ≤ s)
    (expansion : OddLayers.Expanded k s (m (2*k+1) s)) :
    Band.Unimodal (m (2*k+1) s) :=
  OddLayers.expandedTurn k s _ expansion (cover h (2*k+1) s (by omega) hs)

theorem integralMargin {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (l m r L R c near far scale : α)
    (prod : L*R = l*r) (hl : 0 ≤ L) (hr : 0 ≤ R) (hc : 0 ≤ c)
    (id : near+far = c*(2*m-L-R)) (hp : 0 < scale)
    (main : 3*scale ≤ 5*near) (loss : -(5*scale) ≤ 16*far) :
    l*r < m*m := by
  apply Fourier.tilted l m r L R c prod hl hr hc
  linarith only [id,hp,main,loss]

#print axioms cover
#print axioms oddTurn
#print axioms integralMargin
end AllBands

namespace AllBands

def Wide (m : Rows) (n s : ℕ) : Prop :=
  ∀ i, n*s ≤ i+s → i ≤ n*s+s →
    m (2*n) s (i-1)*m (2*n) s (i+1) < m (2*n) s i*m (2*n) s i

def Middle (m : Rows) (n s : ℕ) : Prop :=
  ∀ h, s ≤ 2*h → h < s →
    m (2*n) s (n*s-h-1) ≤ m (2*n) s (n*s-h) ∧
    m (2*n) s (n*s+h) ≤ m (2*n) s (n*s+h-1)

/-- Additional requirements for transferring a central estimate to an entire row.
    Each small or large case here is a separate proof obligation. -/
structure Transfer (m : Rows) : Prop where
  support : ∀ n s i, 9 ≤ n → 2 ≤ s → 2*(n*s) ≤ i → m (2*n) s i = 0
  odd : ∀ k s, 8 ≤ k → 2 ≤ s → OddLayers.Expanded k s (m (2*k+1) s)
  symmetric : ∀ n s, 8 ≤ n → n % 2 = 0 → 2 ≤ s → Band.Unimodal (m (2*n) s)
  located : ∀ n s, 9 ≤ n → n % 2 = 1 → 2 ≤ s →
    EvenBand.Localized (n*s) s (m (2*n) s)
  wideA : ∀ n s, 9 ≤ n → n ≤ 19 → n % 2 = 1 → 2 ≤ s → s ≤ 256 → Wide m n s
  wideB : ∀ n s, 21 ≤ n → n ≤ 127 → n % 2 = 1 → 2 ≤ s → s ≤ 12 → Wide m n s
  wideSmooth : ∀ n s, 20 ≤ n → n % 2 = 1 → 13 ≤ s → s ≤ 256 → Wide m n s
  wideLong : ∀ n s, 129 ≤ n → n % 2 = 1 → 2 ≤ s → s ≤ 1024*(2*n)^3 → Wide m n s
  midFinite : ∀ n s, 9 ≤ n → n ≤ 127 → n % 2 = 1 → 256 ≤ s → Middle m n s
  midLong : ∀ n s, 129 ≤ n → n % 2 = 1 → 1024*(2*n)^3 ≤ s → Middle m n s

theorem splitEven {m : Rows} (q : Transfer m) (n s : ℕ)
    (hn : 9 ≤ n) (par : n % 2 = 1) (hs : 2 ≤ s) : Wide m n s ∨ Middle m n s := by
  by_cases hl : 129 ≤ n
  · rcases le_total s (1024*(2*n)^3) with a|b
    · exact Or.inl (q.wideLong n s hl par hs a)
    exact Or.inr (q.midLong n s hl par b)
  by_cases hm : 256 ≤ s
  · exact Or.inr (q.midFinite n s hn (by omega) par hm)
  left
  by_cases ha : n ≤ 19
  · exact q.wideA n s hn ha par hs (by omega)
  by_cases hb : s ≤ 12
  · exact q.wideB n s (by omega) (by omega) par hs hb
  exact q.wideSmooth n s (by omega) par (by omega) (by omega)

theorem rectangles {m : Rows} (h : Inputs m) (q : Transfer m) (r s : ℕ)
    (hr : 16 ≤ r) (hs : 2 ≤ s) : Band.Unimodal (m r s) := by
  have cases : (∃ n, r = 2*n) ∨ (∃ k, r = 2*k+1) := by
    by_cases u : r % 2 = 0
    · exact Or.inl ⟨r/2, by omega⟩
    exact Or.inr ⟨r/2,by omega⟩
  rcases cases with ⟨n,rfl⟩|⟨k,rfl⟩
  · by_cases p : n%2 = 0
    · exact q.symmetric n s (by omega) p hs
    have hn : 9 ≤ n := by omega
    have par : n%2 = 1 := by omega
    have located := q.located n s hn par hs
    have support := fun i => q.support n s i hn hs
    have bound : s ≤ n*s := by simpa using Nat.mul_le_mul_right s (show 1 ≤ n by omega)
    rcases splitEven q n s hn par hs with a|b
    · exact located.fullTurn bound support a
    refine located.narrowTurn bound support b ?_
    have c := cover h (2*n) s hr hs
    unfold Central at c
    rw [Nat.mul_assoc] at c
    exact c
  exact oddTurn h k s (by omega) hs (q.odd k s (by omega) hs)

#print axioms splitEven
#print axioms rectangles
end AllBands
