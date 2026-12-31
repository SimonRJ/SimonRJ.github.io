import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Fixed parameters of the contour argument

The rank ratio `γ` is any fixed real number strictly between zero and one.
The integer saddle scale may vary between successive logarithmic blocks,
and `root M` is the real square root of the number of colours times the degree
attached to the integer part `M`. For ordinary partitions there is one colour. All thresholds below may depend on this data.
-/
noncomputable section
open Real
namespace OPAC038
end OPAC038
namespace OPAC038.Abel
end OPAC038.Abel
namespace OPAC038.Adjacent
end OPAC038.Adjacent
namespace OPAC038.Binomial
end OPAC038.Binomial
namespace OPAC038.BlockCriterion
end OPAC038.BlockCriterion
namespace OPAC038.Blocks
end OPAC038.Blocks
namespace OPAC038.Character
end OPAC038.Character
namespace OPAC038.Compact
end OPAC038.Compact
namespace OPAC038.Compact.Powers
end OPAC038.Compact.Powers
namespace OPAC038.Corners
end OPAC038.Corners
namespace OPAC038.Coupled
end OPAC038.Coupled
namespace OPAC038.Coupled.Reality
end OPAC038.Coupled.Reality
namespace OPAC038.CoupledClass
end OPAC038.CoupledClass
namespace OPAC038.CycleWeights
end OPAC038.CycleWeights
namespace OPAC038.Divisor
end OPAC038.Divisor
namespace OPAC038.EqualBlock
end OPAC038.EqualBlock
namespace OPAC038.Euler
end OPAC038.Euler
namespace OPAC038.Fermion
end OPAC038.Fermion
namespace OPAC038.Fit
end OPAC038.Fit
namespace OPAC038.FrobeniusPoly
end OPAC038.FrobeniusPoly
namespace OPAC038.Growth
end OPAC038.Growth
namespace OPAC038.Harmonic
end OPAC038.Harmonic
namespace OPAC038.Insertion
end OPAC038.Insertion
namespace OPAC038.Limit
end OPAC038.Limit
namespace OPAC038.Limit.Enclosure
end OPAC038.Limit.Enclosure
namespace OPAC038.Moment
end OPAC038.Moment
namespace OPAC038.NoOnes
end OPAC038.NoOnes
namespace OPAC038.PartitionTail
end OPAC038.PartitionTail
namespace OPAC038.Peel
end OPAC038.Peel
namespace OPAC038.Reduction
end OPAC038.Reduction
namespace OPAC038.Reflection
end OPAC038.Reflection
namespace OPAC038.Schur
end OPAC038.Schur
namespace OPAC038.Schur.Space
end OPAC038.Schur.Space
namespace OPAC038.SignCharacter
end OPAC038.SignCharacter
namespace OPAC038.SignRow
end OPAC038.SignRow
namespace OPAC038.Singletons
end OPAC038.Singletons
namespace OPAC038.Standard
end OPAC038.Standard
namespace OPAC038.TailCore
end OPAC038.TailCore
namespace OPAC038.Tilt
end OPAC038.Tilt
namespace OPAC038.Tilt.Arc
end OPAC038.Tilt.Arc
namespace OPAC038.Tilt.Chord
end OPAC038.Tilt.Chord
namespace OPAC038.Tilt.Comparison
end OPAC038.Tilt.Comparison
namespace OPAC038.Tilt.Kernel
end OPAC038.Tilt.Kernel
namespace OPAC038.Torus
end OPAC038.Torus
namespace OPAC038.Torus.Chart
end OPAC038.Torus.Chart
namespace OPAC038.Torus.Cluster
end OPAC038.Torus.Cluster
namespace OPAC038.Torus.Deformation
end OPAC038.Torus.Deformation
namespace OPAC038.Torus.Dominance
end OPAC038.Torus.Dominance
namespace OPAC038.Torus.Iterated
end OPAC038.Torus.Iterated
namespace OPAC038.Torus.Iterated.Fitted
end OPAC038.Torus.Iterated.Fitted
namespace OPAC038.Torus.Iterated.Fitted.Outside
end OPAC038.Torus.Iterated.Fitted.Outside
namespace OPAC038.Torus.Iterated.Fitted.Outside.Riemann
end OPAC038.Torus.Iterated.Fitted.Outside.Riemann
namespace OPAC038.Torus.Iterated.Later
end OPAC038.Torus.Iterated.Later
namespace OPAC038.Torus.Iterated.MainMass
end OPAC038.Torus.Iterated.MainMass
namespace OPAC038.Torus.Iterated.PhaseSum
end OPAC038.Torus.Iterated.PhaseSum
namespace OPAC038.Torus.Iterated.Stage
end OPAC038.Torus.Iterated.Stage
namespace OPAC038.Torus.Iterated.Stage.Pivot
end OPAC038.Torus.Iterated.Stage.Pivot
namespace OPAC038.Torus.Limit
end OPAC038.Torus.Limit
namespace OPAC038.Torus.Spread
end OPAC038.Torus.Spread
namespace OPAC038.TransportFix
end OPAC038.TransportFix
namespace OPAC038.Typical
end OPAC038.Typical
namespace OPAC038.Virtual
end OPAC038.Virtual
namespace OPAC038.WindowLaw
end OPAC038.WindowLaw
namespace Contour.Tilt

namespace Saddle

def alpha := π / √6

theorem sineDerivative (a : ℝ) : HasDerivAt sin (cos a) a := Real.hasDerivAt_sin a

theorem alpha_low : 32/25 ≤ alpha := by
  have u : √6 ≤ 2.45 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have p := Real.pi_gt_d6
  unfold alpha
  rw [le_div_iff₀ (by positivity)]
  linarith only [u,p]

theorem alpha_bounds : 1 ≤ alpha ∧ alpha ≤ 36/25 := by
  refine ⟨le_trans (by norm_num) alpha_low,?_⟩
  have v : 61/25 ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have p := Real.pi_lt_d6
  unfold alpha
  rw [div_le_iff₀ (by positivity)]
  linarith only [v,p]

theorem alpha_pos : 0 < alpha := by linarith only [alpha_low]

end Saddle

class Setup where
  γ : ℝ
  pos : 0 < γ
  lt : γ < 1
  scale : ℕ → ℕ
  low : ∀ d, 2^(8*d) ≤ scale d
  high : ∀ d, scale d ≤ 2^(8*d + d/100)
  root : ℕ → ℝ
  root_low : ∀ M : ℕ, (M:ℝ) ≤ root M
  root_high : ∀ M : ℕ, root M ≤ M+1
  col : ℕ
  col_pos : 0 < col
  share : ℝ
  share_pos : 0 < share
  share_le : share*(col:ℝ)^4 ≤ 1/10^16

variable [Setup]

/-- The rank ratio. -/
def gam : ℝ := Setup.γ
/-- The real square root of the degree. -/
def rt (M : ℕ) : ℝ := Setup.root M
/-- The number of colours. -/
def col : ℕ := Setup.col
/-- A bound for all losses that depend on the number of colours. -/
def spare : ℝ := 1024^(4*col)
/-- Room left between the ratio and one. -/
def slk : ℝ := 1 - gam
/-- Relative tolerance in every trace and separation test. -/
def tol : ℝ := slk/200
/-- Coefficient of the retained angular surplus. -/
def kap : ℝ := tol*Setup.share
/-- Upper bound for the squared rank divided by the real scale. -/
def rcap : ℝ := (gam + slk/4)/Saddle.alpha
/-- An upper bound for all logarithmic steps used below. -/
def thin : ℝ := gam*slk/10^6

theorem gam_pos : 0 < gam := Setup.pos
theorem col_pos : 0 < col := Setup.col_pos
theorem col_one : (1:ℝ) ≤ col := by exact_mod_cast col_pos
theorem spare_one : 1 ≤ spare := one_le_pow₀ (by norm_num)
theorem spare_pos : 0 < spare := by linarith only [spare_one]
theorem gam_lt : gam < 1 := Setup.lt
theorem slk_pos : 0 < slk := by unfold slk; linarith only [gam_lt]
theorem slk_lt : slk < 1 := by unfold slk; linarith only [gam_pos]
theorem tol_pos : 0 < tol := div_pos slk_pos (by norm_num)
theorem tol_le : tol ≤ 1/200 := by unfold tol; linarith only [slk_lt]
theorem kap_pos : 0 < kap := mul_pos tol_pos Setup.share_pos
theorem kap_col : kap*(col:ℝ)^4 ≤ tol/10^16 := by
  unfold kap col
  linarith only [mul_le_mul_of_nonneg_left Setup.share_le tol_pos.le]
theorem kap_tol : kap ≤ tol/10^16 :=
  (le_mul_of_one_le_right kap_pos.le (one_le_pow₀ col_one)).trans kap_col
theorem kap_le : kap ≤ 1/10^16 := by linarith only [kap_tol,tol_le]
theorem thin_pos : 0 < thin := by
  unfold thin; have := gam_pos; have := slk_pos; positivity
theorem thin_slk : thin ≤ slk/10^6 := by
  unfold thin
  linarith only [mul_le_mul_of_nonneg_right gam_lt.le slk_pos.le]
theorem thin_gam : thin ≤ gam/10^6 := by
  unfold thin
  linarith only [mul_le_mul_of_nonneg_left slk_lt.le gam_pos.le]
theorem thin_le : thin ≤ 1/10^6 := by linarith only [thin_gam,gam_lt]
theorem rcap_pos : 0 < rcap :=
  div_pos (by linarith only [gam_pos,slk_pos]) Saddle.alpha_pos
theorem rcap_le : rcap ≤ 25/32 := by
  unfold rcap
  rw [div_le_iff₀ Saddle.alpha_pos]
  linarith only [Saddle.alpha_low,show gam+slk/4 ≤ 1 by unfold slk; linarith only [gam_lt]]
theorem rcap_alpha : rcap*Saddle.alpha = 1 - 3/4*slk := by
  rw [rcap,div_mul_cancel₀ _ Saddle.alpha_pos.ne',slk]
  ring

/-- Reciprocal tolerance; every numerical price below is scaled by it. -/
def lam : ℝ := 1/(10^16*kap)
/-- Reciprocal of the angular coefficient. -/
def cst : ℝ := 10^16*lam
/-- Box radius used in the final integral. -/
def rad : ℝ := 10^15*lam

theorem lam_low : 200 ≤ lam := by
  have := kap_pos
  unfold lam
  rw [le_div_iff₀ (by positivity)]
  linarith only [kap_tol,tol_le]
theorem lam_pos : 0 < lam := by linarith only [lam_low]
theorem lam_slk : 200/slk ≤ lam := by
  have := kap_pos
  unfold lam
  rw [div_le_div_iff₀ slk_pos (by positivity)]
  have := kap_tol
  unfold tol at this
  linarith only [this]
theorem cst_pos : 0 < cst := by unfold cst; have := lam_pos; positivity
theorem cst_low : 10^16 ≤ cst := by unfold cst; linarith only [lam_low]
theorem cst_col : 10^16*(col:ℝ)^4 ≤ cst := by
  have := kap_pos
  unfold cst lam
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith only [kap_col,tol_le]
theorem cst_kap : cst*kap = 1 := by
  unfold cst lam
  field_simp [kap_pos.ne']
theorem kap_cst : kap*cst = 1 := by rw [mul_comm,cst_kap]
theorem rad_low : 10^15 ≤ rad := by unfold rad; linarith only [lam_low]

theorem rt_low (M : ℕ) : (M:ℝ) ≤ rt M := Setup.root_low M
theorem rt_high (M : ℕ) : rt M ≤ M+1 := Setup.root_high M
theorem rt_nonneg (M : ℕ) : 0 ≤ rt M := (Nat.cast_nonneg _).trans (rt_low M)
theorem rt_le {m M : ℕ} (h : m ≤ M) : (m:ℝ) ≤ rt M :=
  (Nat.cast_le.mpr h).trans (rt_low M)
theorem rt_pos {M : ℕ} (h : 0 < M) : 0 < rt M :=
  (Nat.cast_pos.mpr h).trans_le (rt_low M)
theorem rt_two {M : ℕ} (h : 0 < M) : rt M ≤ 2*M := by
  have a : (1:ℝ) ≤ M := by exact_mod_cast h
  linarith only [rt_high M,a]

/-- The rank test used at every integer scale. -/
def Cap (r M : ℕ) : Prop := (r:ℝ)^2 ≤ rcap*rt M

theorem Cap.nat {r M : ℕ} (h : Cap r M) (big : 8 ≤ M) : r^2 ≤ M := by
  have a : (8:ℝ) ≤ M := by exact_mod_cast big
  have b := mul_le_mul_of_nonneg_right rcap_le (rt_nonneg M)
  have c : (r:ℝ)^2 < M+1 := by
    unfold Cap at h
    linarith only [h,b,rt_high M,a]
  have d : r^2 < M+1 := by exact_mod_cast c
  omega

theorem Cap.real {r M : ℕ} (h : Cap r M) : (r:ℝ)^2 ≤ 25/32*rt M :=
  h.trans (mul_le_mul_of_nonneg_right rcap_le (rt_nonneg M))

theorem Cap.le {r s M : ℕ} (h : Cap s M) (le : r ≤ s) : Cap r M :=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) 2).trans h

/-- First rank at which the row construction stops. -/
def goal (M : ℕ) : ℝ := √(gam/Saddle.alpha) * √(rt M)

theorem goal_sq (M : ℕ) : goal M ^ 2 = gam/Saddle.alpha*rt M := by
  rw [goal,mul_pow,Real.sq_sqrt (div_nonneg gam_pos.le Saddle.alpha_pos.le),
    Real.sq_sqrt (rt_nonneg M)]

theorem goal_nonneg (M : ℕ) : 0 ≤ goal M := by unfold goal; positivity

theorem goal_pos {M : ℕ} (h : 0 < M) : 0 < goal M := by
  have a := gam_pos
  have b := Saddle.alpha_pos
  have c := rt_pos h
  unfold goal; positivity

section Positivity
open Lean Meta Qq Mathlib.Meta.Positivity

/-- The real scale is nonnegative. -/
@[positivity rt _]
def evalRt : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@rt $i $M) =>
    assertInstancesCommute
    pure (.nonnegative q(rt_nonneg $M))
  | _, _, _ => throwError "not the real scale"

@[positivity lam]
def evalLam : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@lam $i) =>
    assertInstancesCommute
    pure (.positive q(lam_pos))
  | _, _, _ => throwError "not lam"

@[positivity cst]
def evalCst : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@cst $i) =>
    assertInstancesCommute
    pure (.positive q(cst_pos))
  | _, _, _ => throwError "not cst"

@[positivity tol]
def evalTol : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@tol $i) =>
    assertInstancesCommute
    pure (.positive q(tol_pos))
  | _, _, _ => throwError "not tol"

@[positivity kap]
def evalKap : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@kap $i) =>
    assertInstancesCommute
    pure (.positive q(kap_pos))
  | _, _, _ => throwError "not kap"

@[positivity slk]
def evalSlk : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@slk $i) =>
    assertInstancesCommute
    pure (.positive q(slk_pos))
  | _, _, _ => throwError "not slk"

@[positivity gam]
def evalGam : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@gam $i) =>
    assertInstancesCommute
    pure (.positive q(gam_pos))
  | _, _, _ => throwError "not gam"

@[positivity rcap]
def evalRcap : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@rcap $i) =>
    assertInstancesCommute
    pure (.positive q(rcap_pos))
  | _, _, _ => throwError "not rcap"

@[positivity thin]
def evalThin : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@thin $i) =>
    assertInstancesCommute
    pure (.positive q(thin_pos))
  | _, _, _ => throwError "not thin"

@[positivity Saddle.alpha]
def evalAlpha : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℝ), ~q(Saddle.alpha) =>
    assertInstancesCommute
    pure (.positive q(Saddle.alpha_pos))
  | _, _, _ => throwError "not alpha"

end Positivity

end Contour.Tilt
