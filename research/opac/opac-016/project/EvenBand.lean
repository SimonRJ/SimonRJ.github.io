import Band

/-!
Even rectangles. The reserve estimate is an exact coefficient calculation
conditional on the selection identities and the monotonicity of the marked
and unmarked residual rows. All rows are in the orientation from the nearest end.
-/
namespace EvenBand
abbrev Row := ℕ → ℤ

/-- First difference with the missing term at index -1 set to zero. -/
def delta (f : Row) : Row
  | 0 => f 0
  | j+1 => f (j+1)-f j

/-- A shift right by one degree. -/
def shift (f : Row) : Row
  | 0 => 0
  | j+1 => f j

/-- The coefficients of xJ'(x)-J_y(x,1). -/
def marked (J Y : Row) : Row := fun i => (i:ℤ)*J i - Y i

theorem previousBound (J : Row) (inc : ∀ i, delta J i ≤ delta J (i+1))
    (j : ℕ) : shift J j ≤ j * delta J j := by
  induction j with
  | zero => simp [shift]
  | succ i ih =>
    have eq : J i = shift J i + delta J i := by
      cases i <;> simp [shift,delta]
    have hm := mul_le_mul_of_nonneg_left (inc i) (show 0 ≤ (i:ℤ)+1 by omega)
    rw [shift,Nat.cast_succ]
    linarith only [eq,ih,hm]

theorem derivativeBound (J Y : Row) (inc : ∀ i, delta J i ≤ delta J (i+1))
    (mark : ∀ i, 0 ≤ delta (marked J Y) i) (j : ℕ) :
    delta Y j ≤ 2*j*delta J j := by
  have hp := previousBound J inc j
  have hm := mark j
  cases j with
  | zero =>
    simp [delta,marked] at hm ⊢
    omega
  | succ i =>
    simp only [shift,delta,marked,Nat.cast_succ] at hp hm ⊢
    linarith only [hp,hm]

/-- H_j = w J_j + [x^j](x J/(1+x)) - Y_j in the range under consideration. -/
theorem reserveLower (w j : ℕ) (H J Q Y : Row)
    (rangeId : ∀ i ≤ j, H i = w*J i + Q i - Y i)
    (inc : ∀ i, delta J i ≤ delta J (i+1))
    (mark : ∀ i, 0 ≤ delta (marked J Y) i)
    (extra : 0 ≤ delta Q j) :
    ((w:ℤ)-2*j)*delta J j ≤ delta H j := by
  have bound := derivativeBound J Y inc mark j
  have eq : delta H j = w*delta J j + delta Q j - delta Y j := by
    cases j with
    | zero => exact rangeId 0 le_rfl
    | succ i =>
      rw [delta,rangeId _ le_rfl,rangeId i (by omega)]
      simp only [delta]
      ring
  rw [eq]
  linarith only [bound,extra]

theorem reserveHalf (w j : ℕ) (H J Q Y : Row)
    (rangeId : ∀ i ≤ j, H i = w*J i + Q i - Y i)
    (inc : ∀ i, delta J i ≤ delta J (i+1))
    (mark : ∀ i, 0 ≤ delta (marked J Y) i)
    (extra : 0 ≤ delta Q j)
    (nonneg : 0 ≤ delta J j)
    (width : 4*j ≤ w) :
    (w:ℤ)*delta J j ≤ 2*delta H j := by
  have le := reserveLower w j H J Q Y rangeId inc mark extra
  have h := mul_le_mul_of_nonneg_right (show 4*(j:ℤ) ≤ w by omega) nonneg
  linarith only [le,h]

/-- A strict band around the midpoint plus the inward comparisons from both ends.
The width is measured in integer degrees, rounded up for a half-step band. -/
theorem turn (m : Row) (p d : ℕ) (hd : d ≤ p)
    (nn : ∀ i, 0 ≤ m i) (support : ∀ i, 2*p ≤ i → m i = 0)
    (left : ∀ h, d ≤ h → h<p → m (p-h-1) ≤ m (p-h))
    (right : ∀ h, d ≤ h → h<p → m (p+h) ≤ m (p+h-1))
    (center : ∀ i, p ≤ i+d → i ≤ p+d → m (i-1)*m (i+1) < m i*m i) :
    Band.Unimodal m := by
  apply Band.oneTurn m (p-d) (p+d) (by omega) nn
  · intro i hi
    have a := left (p-i-1) (by omega) (by omega)
    rwa [show p-(p-i-1)-1=i by omega,show p-(p-i-1)=i+1 by omega] at a
  · intro i hi
    by_cases b : 2*p ≤ i+1
    · rw [support _ b]; exact nn _
    have a := right (i+1-p) (by omega) (by omega)
    rwa [show p+(i+1-p)=i+1 by omega,show i+1-1=i by omega] at a
  · intro i hi hj
    exact center i (by omega) (by omega)

theorem halfBandTurn (m : Row) (p s : ℕ) (hs : s ≤ p)
    (nn : ∀ i, 0 ≤ m i) (support : ∀ i, 2*p ≤ i → m i = 0)
    (left : ∀ h, s ≤ 2*h → h<p → m (p-h-1) ≤ m (p-h))
    (right : ∀ h, s ≤ 2*h → h<p → m (p+h) ≤ m (p+h-1))
    (center : ∀ i, 2*p ≤ 2*i+s → 2*i ≤ 2*p+s → m (i-1)*m (i+1) < m i*m i) :
    Band.Unimodal m := by
  let d := (s+1)/2
  apply Band.oneTurn m (p-d) (p+d) (by omega) nn
  · intro i hi
    have a := left (p-i-1) (by unfold d at hi; omega) (by omega)
    rwa [show p-(p-i-1)-1=i by omega,show p-(p-i-1)=i+1 by omega] at a
  · intro i hi
    by_cases b : 2*p ≤ i+1
    · rw [support _ b]; exact nn _
    have a := right (i+1-p) (by unfold d at hi; omega) (by omega)
    rwa [show p+(i+1-p)=i+1 by omega,show i+1-1=i by omega] at a
  · intro i hi hj
    unfold d at hi hj
    exact center i (by omega) (by omega)

#print axioms previousBound
#print axioms derivativeBound
#print axioms reserveLower
#print axioms reserveHalf
#print axioms turn
#print axioms halfBandTurn
end EvenBand
