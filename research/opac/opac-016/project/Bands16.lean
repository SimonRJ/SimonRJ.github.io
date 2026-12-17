import CoreStep

/-! Converting signed comparisons on scaled intervals into integer central
data, with explicit bounds on the two outer tails and the mode interval. -/
namespace CoreStep
open OPAC016
set_option maxHeartbeats 1600000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Bounds16 (μ σ : F) (a l u b : ℤ) : Prop where
  lower : μ - 6/100*σ - 1 ≤ (l:F)
  upper : (u:F) ≤ μ + 6/100*σ
  left : ∀ i : ℤ, i < a → 26*σ ≤ 10*(μ-(i:F))
  right : ∀ i : ℤ, b < i → 26*σ ≤ 10*((i:F)-μ)

/-- Use closed endpoints for every signed comparison. At an integral upper
edge of the possible mode interval, the negative comparison already applies
there, so that the last possible mode is its predecessor. -/
theorem choose16 (fl : ∀ x : F, ∃ k : ℤ, (k:F) ≤ x ∧ x < (k:F)+1)
    (f : ZSeq) (μ σ : F) (wide : 38 ≤ σ) (nn : ∀ i, 0 ≤ f i)
    (neg : ∀ i : ℤ, 6/100*σ ≤ (i:F)-μ → (i:F)-μ ≤ 26/10*σ → diff f i < 0)
    (pos : ∀ i : ℤ, 6/100*σ ≤ μ-(i:F) → μ-(i:F) ≤ 26/10*σ → 0 < diff f i)
    (cc : ∀ i : ℤ, |(i:F)+1/2-μ| ≤ 2/10*σ → f (i-1)+f (i+1) ≤ 2*f i) :
    ∃ a l u b, CentralData f a l u b ∧ Bounds16 μ σ a l u b := by
  have ceil (x : F) : ∃ k : ℤ, x ≤ (k:F) ∧ (k:F) < x+1 := by
    obtain ⟨t,lo,hi⟩ := fl (-x)
    refine ⟨-t, ?_, ?_⟩ <;> rw [Int.cast_neg] <;> linarith
  obtain ⟨a,a₀,a₁⟩ := ceil (μ - 26/10*σ)
  obtain ⟨l,l₀,l₁⟩ := fl (μ - 6/100*σ)
  obtain ⟨u,u₀,u₁⟩ : ∃ u : ℤ, μ + 6/100*σ ≤ (u:F)+1 ∧ (u:F) < μ + 6/100*σ := by
    obtain ⟨t,lo,hi⟩ := ceil (μ + 6/100*σ)
    refine ⟨t-1, ?_, ?_⟩ <;> rw [Int.cast_sub,Int.cast_one] <;> linarith only [lo,hi]
  obtain ⟨b,b₀,b₁⟩ := fl (μ + 26/10*σ)
  refine ⟨a,l,u,b,⟨nn,?_,?_,?_,?_⟩,⟨?_,u₁.le,?_,?_⟩⟩
  · refine ⟨?_,?_,?_⟩
    · exact_mod_cast (show (a:F) ≤ (l:F) by linarith only [a₁,l₁,wide])
    · exact_mod_cast (show (l:F) ≤ (u:F) by linarith only [l₀,u₀,wide])
    exact_mod_cast (show (u:F) < (b:F) by linarith only [u₁,b₁,wide])
  · intro i ai il
    have x : (a:F) ≤ (i:F) := by exact_mod_cast ai
    have y : (i:F) ≤ (l:F) := by exact_mod_cast il
    exact pos i (by linarith only [y,l₀]) (by linarith only [x,a₀])
  · intro i ui ib
    have x : (u:F)+1 ≤ (i:F) := by exact_mod_cast (show u+1 ≤ i by omega)
    have y : (i:F) ≤ (b:F) := by exact_mod_cast ib
    exact neg i (by linarith only [x,u₀]) (by linarith only [y,b₀])
  · intro i li iu
    have x : (l:F)-2 ≤ (i:F) := by exact_mod_cast li
    have y : (i:F) ≤ (u:F)+3 := by exact_mod_cast iu
    exact cc i (abs_le.mpr ⟨by linarith only [x,l₁,wide],by linarith only [y,u₁,wide]⟩)
  · linarith only [l₁]
  · intro i ia
    have x : (i:F)+1 ≤ (a:F) := by exact_mod_cast (show i+1 ≤ a by omega)
    linarith only [x,a₁]
  intro i bi
  have x : (b:F)+1 ≤ (i:F) := by exact_mod_cast (show b+1 ≤ i by omega)
  linarith only [x,b₁]

#print axioms choose16
end CoreStep
