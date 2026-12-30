import Hopkins.TCSaddlePair
import Hopkins.TCCellDefs

/-! # The canonical balanced placement and its exact algebra -/
noncomputable section
namespace Hopkins
open Filter Metric Topology Set
open scoped ComplexConjugate

def tcCanonical : Finset ℕ × Finset ℕ := ({0},Finset.range 3)

theorem tcCanonical_mem : tcCanonical ∈ twoSixAssignments ∧ twoSixBalanced tcCanonical := by
  unfold twoSixBalanced tcCanonical twoSixAssignments
  decide

def tcSpeeds (c e : ℝ → ℂ) (t s : ℝ) (i : Fin 8) :=
  ‖rawTangent (tcPick c e i) (tcCenter t s tcCanonical i)‖

def tcEight (A B C D : ℝ → ℂ) (x : Fin 8 → ℝ) : ℂ :=
  A (x 0) * B (x 1) * (∏ i : Fin 3, C (![x 2,x 3,x 4] i)) *
    (∏ i : Fin 3, D (![x 5,x 6,x 7] i))

def tcEdges (c e : ℝ → ℂ) (t s : ℝ) (a b z w : ℂ) (r : ℝ)
    (k l : ℕ) (G : ℂ → ℂ) (x : Fin 8 → ℝ) :=
  tcEight (tcLocalFactor c t a z z r k G) (tcLocalFactor c (1-t) a z (conj z) r k G)
    (tcLocalFactor e s b w w r l G) (tcLocalFactor e (1-s) b w (conj w) r l G) x

def tcPoints (c e : ℝ → ℂ) (t s : ℝ) (a b z w : ℂ) (r : ℝ) (x : Fin 8 → ℝ) :=
  balancedPeakNodes c e t s a b z w (Real.sqrt r) (x 0) (x 1)
    ![x 2,x 3,x 4] ![x 5,x 6,x 7]

def tcCurves (c e : ℝ → ℂ) (a b z w : ℂ) :=
  tcPick (movePoint a z ∘ c) (movePoint b w ∘ e)

def tcArgs (c e : ℝ → ℂ) (t s r : ℝ) (x : Fin 8 → ℝ) :=
  tcLocalPoint t s tcCanonical (tcSpeeds c e t s) r x

theorem tcPoints_eq (c e : ℝ → ℂ) (t s : ℝ) (a b z w : ℂ) (r : ℝ) (x : Fin 8 → ℝ) :
    contourNodes (tcCurves c e a b z w) (tcArgs c e t s r x) =
      tcPoints c e t s a b z w r x := by
  funext i
  fin_cases i <;> rfl

def tcRoots (z w : ℂ) (i : Fin 8) : ℂ :=
  if tcUpper tcCanonical i then tcPick z w i else conj (tcPick z w i)

theorem tcBase_prod {z w : ℂ} {r : ℝ} (k l : ℕ) (G : ℂ → ℂ)
    (hr : 0 < r) (hz : z ≠ 0) (hw : w ≠ 0) (hs : ∀ y, G (conj y) = conj (G y)) :
    (∏ i : Fin 8, tcBase (tcPick k l i) G r (tcRoots z w i)) =
    (Real.exp (r*(2*cost G ((k:ℝ)/r) z + 6*cost G ((l:ℝ)/r) w)):ℂ) := by
  rw [Fin.prod_univ_eight]
  change tcBase k G r z * tcBase k G r (conj z) * tcBase l G r w * tcBase l G r w *
    tcBase l G r w * tcBase l G r (conj w) * tcBase l G r (conj w) *
    tcBase l G r (conj w) = _
  rw [show r*(2*cost G ((k:ℝ)/r) z + 6*cost G ((l:ℝ)/r) w) =
    2*r*cost G ((k:ℝ)/r) z + (3:ℕ)*(2*r*cost G ((l:ℝ)/r) w) by push_cast; ring,
    Real.exp_add,Real.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    ← tcBase_pair _ hr hz (hs z),← tcBase_pair _ hr hw (hs w)]
  ring

theorem tcEdges_prod (c e : ℝ → ℂ) (t s : ℝ) (a b z w : ℂ) (r : ℝ)
    (k l : ℕ) (G : ℂ → ℂ) (x : Fin 8 → ℝ) :
    tcEdges c e t s a b z w r k l G x =
    ∏ i, (logJac (tcCurves c e a b z w i) (tcArgs c e t s r x i) /
      (tcSpeeds c e t s i : ℂ) * tcRatio (tcPick k l i) G r (tcRoots z w i)
      (tcPoints c e t s a b z w r x i)) := by
  rw [← tcPoints_eq,tcEdges,tcEight,Fin.prod_univ_three,Fin.prod_univ_three]
  simp only [← mul_assoc]
  rw [Fin.prod_univ_eight]
  rfl

theorem tcEdges_eq (c e : ℝ → ℂ) (t s : ℝ) (a b z w : ℂ) (r : ℝ)
    (k l : ℕ) (G : ℂ → ℂ) (x : Fin 8 → ℝ)
    (hr : 0 < r) (hz : z ≠ 0) (hw : w ≠ 0) (hs : ∀ y, G (conj y) = conj (G y)) :
    tcEdges c e t s a b z w r k l G x =
      contourJacobian (tcCurves c e a b z w) (tcArgs c e t s r x) /
      ((∏ i, tcSpeeds c e t s i : ℝ):ℂ) *
      ((∏ i, clusterTerm (tcPick k l i) G r (tcPoints c e t s a b z w r x i)) /
        (Real.exp (r*(2*cost G ((k:ℝ)/r) z + 6*cost G ((l:ℝ)/r) w)):ℂ)) := by
  rw [tcEdges_prod,Finset.prod_mul_distrib,Finset.prod_div_distrib,Complex.ofReal_prod]
  simp only [tcRatio,Finset.prod_div_distrib,tcBase_prod k l G hr hz hw hs,contourJacobian]

end Hopkins
