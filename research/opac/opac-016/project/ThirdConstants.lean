import SignedRatio
/-!
The rational enclosures at x=1/3 for the low-end logarithmic coefficient
estimate. The passage from analytic functions to these bounds is a
separate input. The numerical comparisons are reduced in the kernel.
-/
namespace LogRatios.Third

def x : ℚ := 1/3
def U : ℚ := 150/1000
def A : ℚ := 1/6
def c : ℚ := 102/(100*24)
def d : ℚ := 48/100
def y : ℚ := 1-x/5
def D : ℚ := (A*x+c*x*x/y)/d
def D1 : ℚ := (A+c*x*(1+y)/y^2)/d
def U1 : ℚ := (D1+U/100)/(1-x/100-2*U)
def N : ℚ := x+102/(16*24)*x*x*(1+y)/y^2
def N1 : ℚ := 1+102/(16*24)*(2*x*(1+y)/y^2+x*x*(2+y)/(5*y^3))
def den : ℚ := 1-x/100-U
def G1 : ℚ := N1/den+N*(U1+1/100)/den^2
def G2 : ℚ := 102/(16*12)+A/d+1/100
def cap : ℚ := 102/(16*12)
def err : ℚ := G1-1-2*x*(G2-cap)
def ell : ℚ := 15/1000
def W : ℚ := ell*x*(1+U)
def W1 : ℚ := ell*(1+U+x*U1)
def D2 : ℚ := 2*c/(d*y^3)
def U2 : ℚ := (D2+2*U1*(1/100+U1))/(1-x/100-2*U)
def W2 : ℚ := ell*(2*U1+x*U2)
def H1 : ℚ := (W1+x*W2)/(1-W)+x*W1^2/(1-W)^2+(1/100)/(1-x/100)^2

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem rootChecks :
    0 < U ∧ U < (1-x/100)/2 ∧ D < U*(1-x/100-U) ∧
    0 < 1-x/100-2*U ∧ 0 < den ∧ W < 1 ∧ 1/100+A/d < cap := by
  decide +kernel

theorem firstBounds :
    U1 < 594582/1000000 ∧ G1 < 2006824/1000000 ∧ err < 768676/1000000 := by
  decide +kernel

theorem remainingBounds :
    0 ≤ H1 ∧ H1 < 38779/1000000 ∧ err+H1/10 < 4/5 := by
  decide +kernel

theorem budgetAtThird (P B : ℚ) (hB : 10 ≤ B) (majorant : P ≤ B*err + H1) :
    5*P < 4*B := by
  have e := firstBounds.2.2
  have q := remainingBounds.2.1
  have u := mul_lt_mul_of_pos_left e (show 0 < B by linarith only [hB])
  linarith only [u,hB,majorant,q]

#print axioms rootChecks
#print axioms firstBounds
#print axioms remainingBounds
#print axioms budgetAtThird
end LogRatios.Third

namespace LogRatios.Third

/-- Final transfer at the stated rational bounds. The two entry identities,
the signed recurrence, colour bounds and analytic majorant are the inputs. -/
theorem lowAtThird (r s a b : ℕ) (row logCoeff : ℕ → ℚ)
    (hr : 100 ≤ r) (hs : 100 ≤ s)
    (apos : 1 ≤ a) (ha : 2*a ≤ r) (hb : r*(r-3) ≤ 6*b)
    (start : row 0 = (Nat.multichoose a (s-1):ℚ))
    (entry : (r:ℚ)*row 1 =
      (Nat.multichoose a s:ℚ)+b*(Nat.multichoose a (s-2):ℚ)-Nat.multichoose a (s-1))
    (rec : Recurrence row logCoeff (thirdEdge r s))
    (majorant : budget logCoeff (thirdEdge r s) (1/3) ≤ logCoeff 1*err + H1) :
    ∀ i, 0 < i → i < thirdEdge r s → row (i-1)*row (i+1) < row i*row i := by
  intro i hi hj
  have h := rec 0 (by omega)
  simp [start] at h
  have first := entry
  rw [h, ← mul_assoc] at first
  have u := multi_linear r s a b (logCoeff 1) (by omega) (by omega) apos ha hb first
  have floor : (100 : ℚ) ≤ ((min r s : ℕ) : ℚ) := by exact_mod_cast le_min hr hs
  have bound := budgetAtThird _ _ (by linarith only [u,floor]) majorant
  exact thirdLowMinors r s a b row logCoeff (by omega) (by omega) apos ha hb
    start entry rec bound i hi hj

#print axioms lowAtThird
end LogRatios.Third
