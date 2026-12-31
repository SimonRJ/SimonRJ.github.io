import Hopkins.ContourPattern

/-!
# The two events for the random series

The events of a negative and of a positive product of the two polynomials, for any
number of colours, and the sign theorem in the form used for counting.
-/
noncomputable section
open MeasureTheory Filter Topology OPAC038 OPAC038.Singletons Hopkins
namespace SignLaws
variable [Palette]

/-- The property `V` holds eventually along every typical sequence with limit `x`. -/
def Input (s : ℕ → ℝ) (x : ℕ → ℝ) (V typ : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
    (∀ i, f i ∈ columns (m i)) → (∀ i, typ (m i) (f i)) →
    ProfileLimit s x m f → ∀ᶠ i in atTop, V (m i) (f i)

/-- Samples with a pair of saddles for which the product of the two polynomials is
negative (`true`) or positive (`false`). -/
def Side (neg : Bool) (q L j : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∃ u v, PairAt (exponentialX ω) q j u v ∧
    if neg then chebU u (L-1) * chebCube v (L-3) < 0 else 0 < chebU u (L-1) * chebCube v (L-3)}

/-- The entries of one sign in the row. -/
def Signed (neg : Bool) (q L j n : ℕ) (f : ℕ → ℕ) : Prop :=
  if neg then Character.value n (actualRow q L j n) f < 0
  else 0 < Character.value n (actualRow q L j n) f

/-- The sign theorem along typical sequences. -/
theorem side_input (neg : Bool) {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) :
    ∀ᵐ ω ∂model, ω ∈ Side neg q L j → Input (stretch Limit.alpha) (exponentialX ω)
      (Signed neg q L j) (prepared Palette.bad q L j) := by
  filter_upwards [cluster_sign q hq L hL j hj] with ω h
  rintro ⟨u,v,ha,hs⟩ m hm f hf ht hl
  cases neg
  · simp only [Bool.false_eq_true,if_false] at hs
    filter_upwards [h u v ha hs.ne' m hm f hf ht hl] with i hi
    have := pos_of_mul_pos_right hi hs.le
    simp only [Signed,Bool.false_eq_true,if_false]
    exact_mod_cast this
  · simp only [if_true] at hs
    filter_upwards [h u v ha hs.ne m hm f hf ht hl] with i hi
    have := neg_of_mul_pos_right hi hs.le
    simp only [Signed,if_true]
    exact_mod_cast this

end SignLaws
