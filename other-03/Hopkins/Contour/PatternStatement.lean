import TwoStage


/-! The core estimate with one mass bound for each set of exceptional
labels, stated on the torus of core coordinates. It makes no reference to
the auxiliary scales used in its proof. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace Contour
open OPAC038 OPAC038.Torus OPAC038.Character OPAC038.Reflection OPAC038.EqualBlock OPAC038.WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

/-- A list cut into maximal runs of the prescribed lengths. -/
inductive Runs : List ℕ → List ℕ → Prop
  | nil : Runs [] []
  | cons (k h : ℕ) (ks l : List ℕ) (new : h ∉ l) (rest : Runs ks l) :
      Runs (k :: ks) (List.replicate k h ++ l)

/-- One of the cycles of length one is absorbed by the removed part. -/
def reduced (f : ℕ → ℕ) (k : ℕ) := if k = 1 then f k - 1 else f k

/-- A power with its Gaussian majorant at the reference size. -/
def softened (x C : ℝ) (b : ℕ) : ℝ := C^b * Real.exp ((b:ℝ)*(x^2-C^2)/(2*C^2))

/-- The core density at given radii and angles. -/
def coreDensity {r : ℕ} (ρ : Radii) (y : T r) (n : ℕ) (row ks : List ℕ) (f : ℕ → ℕ) (J : ℂ) : ℂ :=
  mon ρ (target row) y * (discriminant ρ (reverseAll 0 ks) y * polynomial ρ n f y) * J

/-- The norm of the core density with its low traces majorised. -/
def coreMajorant {r : ℕ} (ρ : Radii) (y : T r) (row ks : List ℕ) (J : ℂ)
    (f : ℕ → ℕ) (C : ℕ → ℝ) (K n : ℕ) : ℝ :=
  ‖mon ρ (target row) y‖ * ‖discriminant ρ (reverseAll 0 ks) y‖ *
    ‖discriminant ρ (roots r) y‖ * ‖J‖ *
    (∏ i ∈ range K, softened ‖S ρ (i+1:ℕ) y‖ (C (i+1)) (reduced f (i+1))) *
    ∏ i ∈ Ico (K+1) (n+1), ‖S ρ (i:ℕ) y‖ ^ reduced f i

namespace Stage
open OPAC038.Torus.Iterated.Stage
variable {Ω Ω' : Type} [MeasureSpace Ω] [MeasureSpace Ω'] {r : ℕ}

/-- A chart composed with a measure-preserving equivalence. -/
def compose (D : Param Ω r) (e : Ω' ≃ᵐ Ω) (mp : MeasurePreserving e) : Param Ω' r where
  angle := D.angle ∘ e
  radius := D.radius ∘ e
  jac := D.jac ∘ e
  valid := by
    intro u
    obtain ⟨a,b⟩ := D.valid u
    exact ⟨(mp.integrable_comp_emb e.measurableEmbedding).mpr a,(mp.integral_comp' _).trans b⟩
end Stage

/-- Contour data for a row and a column with a mass bound per pattern. -/
structure CorePattern (n : ℕ) (row : List ℕ) (r : ℕ) (f : ℕ → ℕ) (N m ε η : ℝ) where
  ks : List ℕ
  sum : ks.sum = r
  runs : Runs ks row.dropLast
  D : OPAC038.Torus.Iterated.Stage.Param (T r) r
  waves : ∀ (i : ℕ) (k : ℤ), Measurable fun x => wave (D.radius x) i k (D.angle x)
  jac : Measurable D.jac
  label : T r → Finset (Fin r)
  cells : ∀ b, MeasurableSet {x | label x = b}
  C : T r → ℕ → ℝ
  sizes : ∀ k, Measurable fun x => C x k
  X : ℝ
  pos : 0 < X
  main : |(∫ x in {x | label x = ∅},
    coreDensity (D.radius x) (D.angle x) n row ks f (D.jac x)).re - X| ≤ X/10
  mass : |(∫ x in {x | label x = ∅},
    ‖coreDensity (D.radius x) (D.angle x) n row ks f (D.jac x)‖) - X| ≤ X/10
  radii : ∀ x (i : Fin r), |‖wave (D.radius x) i 1 (D.angle x)‖ - 1| ≤ ε
  near : ∀ x, ∃ u : ℂ, ∃ δ : ℝ, ‖u‖ = 1 ∧ 0 ≤ δ ∧ δ ≤ ε ∧ 4*(r:ℝ)*δ^2 ≤ η ∧
    ∀ i : Fin r, i ∉ label x → ‖wave (D.radius x) i 1 (D.angle x) - u‖ ≤ δ
  trace : ∀ x k, 1 ≤ k → reduced f k ≠ 0 →
    N/2 ≤ ‖S (D.radius x) (k:ℕ) (D.angle x)‖ + 3*(label x).card
  size_low : ∀ x k, 1 ≤ k → reduced f k ≠ 0 → N/2 ≤ C x k
  cell : ∀ F : T r → ℝ, Measurable F → (∀ x, 0 ≤ F x) →
    (∀ x, F x ≤ coreMajorant (D.radius x) (D.angle x) row ks (D.jac x) f (C x)
      ⌊(√(n:ℝ))^((17:ℝ)/20)⌋₊ n) →
    ∀ b : Finset (Fin r), b ≠ ∅ → IntegrableOn F {x | label x = b} ∧
      (∫ x in {x | label x = b}, F x) ≤ Real.exp (-m*b.card)*X

end Contour
