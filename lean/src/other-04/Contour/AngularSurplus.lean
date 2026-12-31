import Contour.GapScales

/-!
Interblock Weyl payment with a strictly positive uniform coefficient on both
error terms. No exclusion of roots of unity is made.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Contour.Tilt
open OPAC038 OPAC038.Tilt
variable [Setup]

namespace Sweep
open Arc Comparison Chord
variable {d u n M K s r : ℕ} {t b R : ℝ} {f : ℕ → ℕ} {S : ℕ → ℂ}

def bandTrace (M : ℕ) (δ : ℝ) (S : ℕ → ℂ) (R : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ standard M → 1/δ ≤ (k:ℝ) → (k:ℝ) ≤ 2/δ → ‖S k‖ ≤ 2*R

end Sweep

namespace Sweep
open Arc Chord Comparison

def V (z : C) (δ : ℝ) := log (1+‖z.val-1‖^2/δ^2)
def U (z : C) (δ : ℝ) := min 1 (‖z.val-1‖^2/δ^2)

variable {b t δ : ℝ} {s : ℕ}

end Sweep

namespace Sweep
open Arc Chord Comparison
variable {d u n M K s r : ℕ} {t b δ R : ℝ} {f : ℕ → ℕ} {S : ℕ → ℂ}

def surplus (z : C) (δ : ℝ) (M : ℕ) (R : ℝ) :=
  kap*(V z δ + rt M/R^2 * U z δ)

end Sweep

namespace Sweep
open Arc Chord Comparison

/-- The interblock test with a positive reserve. It is proved separately for
almost every column at every fixed ratio below one. -/
def Paid (M : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → Cap r M →
  ∀ (x t b R : ℝ) (z : C) (S : ℕ → ℂ), -(2:ℝ)/3 ≤ x → x ≤ -(1:ℝ)/3 →
    (rt M)^x ≤ 2*t → t ≤ 2*(rt M)^x → (1-tol)*t ≤ b → b ≤ 2*(rt M)^x →
    0 < R → reference S (standard M) r → bandTrace M ((rt M)^x) S R →
    weylLog z (exp (-b)) + surplus z ((rt M)^x) M R ≤ deficit z (exp (-t)) f S (standard M)

end Sweep

end Contour.Tilt
