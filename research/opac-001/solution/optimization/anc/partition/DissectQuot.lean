import DissectQuint
import MixedConv
namespace OPAC.Dissect
noncomputable section
open Classical Lattice
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem jSymm (p h : Int) (hp : 0<h ∧ h<p) :
    jacobi p h=jacobi p (p-h) := by
  funext N
  have a : finite (line p h N) :=
    trueFinite sigma N (jProperWide _ _ hp)
  unfold jacobi
  rw [(relabel _ (fun x : Int => -x) (fun x => -x) (by simp) (by simp) a).2]
  apply extEval
  intro x
  have w : p*p*T (-x)+2*p*h*(-x)=p*p*T x+2*p*(p-h)*x := by unfold T;grind
  simp only [Function.comp_apply,line,w,(corrections x h).2.2]

theorem jUnit (p h : Int) (hp : admissible p h) : jacobi p h 0=1 := by
  unfold admissible at hp
  by_cases a : 2*h<p
  · exact jOne _ _ (by omega)
  rw [jSymm _ _ (by omega)]
  exact jOne _ _ (by omega)

theorem scaleConv (b f : Series) (a : Int) :
    conv b (timesS a f)=timesS a (conv b f) := by
  funext N
  simp only [conv,timesS]
  rw [←totalMult]
  apply totalBy;intros;grind

theorem convReg (b f : Series) (bf : regular f) : regular (conv b f) := by
  intro n h
  apply zeroTotal
  intro x _;rw [bf _ (by omega),Int.mul_zero]

def E2 (p : Int) := conv (pentSeries p) (pentSeries p)
def ratio (p h k : Int) :=
    divide (jacobi p h) (conv (jacobi p k) (E2 p))

theorem EReg (p : Int) (hp : p=5 ∨ p=7) : regular (E2 p) :=
  convReg _ _ (genRegular sigma (pentProper p hp))

theorem axisReg (p h : Int) (hp : admissible p h) :
    regular (axisSeries p h) := by
  rw [axisGen]
  intro n hn;unfold plusS
  rw [genRegular _ (axisProper _ _ hp false) n hn,genRegular _ (axisProper _ _ hp true) n hn]
  rfl

theorem axisRatio (p h : Int) (hp : admissible p h) :
    axisSeries p h = timesS (twist p h) (ratio p h (residual p h)) := by
  have q := quintupleSeries _ _ hp
  have pp : p=5 ∨ p=7 := by unfold admissible at hp;omega
  have e : conv (jacobi p h) (timesS (twist p h) (axisSeries p h)) =
             conv (jacobi p (residual p h)) (E2 p) := by
    rw [scaleConv,q,E2,pentSquare p pp]
    funext n
    simp only [timesS,twist]
    split <;> omega
  funext n
  unfold timesS ratio
  by_cases hn : 0≤n
  · rw [division _ (timesS (twist p h) (axisSeries p h)) _ 1 0
       (jUnit _ _ hp) (by simp) (fun m _ _ => congrFun e m) n hn (by simp)]
    unfold timesS twist
    split <;> omega
  · rw [axisReg p h hp n (by omega)]
    simp [divide,divStep,show n<0 by omega]

theorem jCanonical (p h k : Int) (hp : 0<h ∧ h<p) (hk : k=h ∨ k=p-h) :
    jacobi p h=jacobi p k := by
  rcases hk with rfl|rfl
  · rfl
  · exact jSymm _ _ hp

theorem productRatio (p h N a b : Int) (hp : admissible p h)
    (ha : a=h ∨ a=p-h) (hb : b=residual p h ∨ b=p-residual p h) :
    product p h N=twist p h * ratio p a b (N+rise p h) := by
  have hh : 0<h ∧ h<p := by unfold admissible at hp;omega
  have hk : 0<residual p h ∧ residual p h<p := by
    unfold residual; unfold admissible at hp;split <;> omega
  have e := congrFun (axisRatio p h hp) (N+rise p h)
  simpa only [axisSeries,timesS,Int.add_sub_cancel,ratio,jCanonical p h a hh ha,
    jCanonical p _ b hk hb] using e

#print axioms productRatio
