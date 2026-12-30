import Hopkins.Contour
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Real affine deformations preserving complex conjugation. -/
noncomputable section
namespace Hopkins
open Filter Topology Set
open scoped ComplexConjugate

def movePoint (z w u : ℂ) :=
  ((w.im / z.im : ℝ) : ℂ) * u + ((w.re - (w.im/z.im)*z.re : ℝ) : ℂ)

theorem movePoint_self {z : ℂ} (hz : 0 < z.im) (w : ℂ) : movePoint z w z = w := by
  apply Complex.ext <;> simp [movePoint,div_mul_cancel₀ _ hz.ne']

theorem movePoint_id {z : ℂ} (hz : 0 < z.im) (u : ℂ) : movePoint z z u = u := by
  simp [movePoint,div_self hz.ne']

theorem movePoint_conj (z w u : ℂ) : movePoint z w (conj u) = conj (movePoint z w u) := by
  simp [movePoint]

theorem movePoint_continuous (z : ℂ) :
    Continuous (fun x : ℂ × ℂ => movePoint z x.1 x.2) := by
  unfold movePoint
  exact ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp continuous_fst).div_const
    z.im)).mul continuous_snd).add (Complex.continuous_ofReal.comp
      ((Complex.continuous_re.comp continuous_fst).sub
        (((Complex.continuous_im.comp continuous_fst).div_const z.im).mul continuous_const)))

theorem tendsto_movePoint {ι : Type*} {l : Filter ι} {w u : ι → ℂ} {z v : ℂ}
    (hz : 0 < z.im) (hw : Tendsto w l (𝓝 z)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => movePoint z (w i) (u i)) l (𝓝 v) := by
  simpa only [Function.comp_def,movePoint_id hz] using
    ((movePoint_continuous z).tendsto (z,v)).comp (hw.prodMk_nhds hu)

theorem contDiffAt_movePoint {n : WithTop ℕ∞} {c : ℝ → ℂ} {t : ℝ}
    (hc : ContDiffAt ℝ n c t) (z w : ℂ) : ContDiffAt ℝ n (movePoint z w ∘ c) t :=
  (contDiffAt_const.mul hc).add contDiffAt_const

theorem contDiffOn_movePoint {n : WithTop ℕ∞} {c : ℝ → ℂ} {s : Set ℝ}
    (hc : ContDiffOn ℝ n c s) (z w : ℂ) : ContDiffOn ℝ n (movePoint z w ∘ c) s :=
  (contDiffOn_const.mul hc).add contDiffOn_const

end Hopkins
