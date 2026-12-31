import DurfeeModes

/-! The Gaussian coefficient as a quotient of three finite products. -/
namespace OPAC.Durfee.PF

theorem gaussHigh (a b : Nat) (h : a<b) : gauss a b=fun _ => 0 := by
  induction a generalizing b with
  | zero => funext n;simp [gauss,show b≠0 by omega]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => simp [gauss,ih b (by omega),ih (b+1) (by omega)]

theorem gaussLow (a b : Nat) : low (gauss a b) := by
  induction a generalizing b with
  | zero => intro n h;simp [gauss,show n≠0 by omega]
  | succ a ih =>
    cases b with
    | zero => exact unitLow
    | succ b =>
      intro n h;simp only [gauss,ih b n h,ih (b+1) (n-↑(b+1:Nat)) (by omega),Int.add_zero]

theorem gaussTop (a : Nat) : gauss a a=unit := by
  induction a with
  | zero => funext n;simp [gauss,unit]
  | succ a ih => simp [gauss,ih,gaussHigh a (a+1) (by omega)]

def rect (a b : Nat) : Series := clear (a+b) (divide a (divide b unit))

theorem rectStep (a b : Nat) (t : Int) :
    rect (a+1) (b+1) t = rect (a+1) b t + rect a (b+1) (t-↑(b+1:Nat)) := by
  let f := clear (a+b+1) (divide (a+1) (divide (b+1) unit))
  have e : rect (a+1) b=delta (b+1) f := by
    unfold rect f
    rw [deltaClear,deltaDivide _ _ (divideLow _ unitLow),topDivide _ unitLow,
      show a+1+b=a+b+1 by omega]
  have h : rect a (b+1)=delta (a+1) f := by
    unfold rect f
    rw [deltaClear,topDivide _ (divideLow _ unitLow),←Nat.add_assoc]
  have g : rect (a+1) (b+1)=delta (a+b+1+1) f := by
    unfold rect f
    rw [show a+1+(b+1)=a+b+1+1 by omega,clear]
  rw [g,e,h]
  simp only [delta]
  rw [show t-↑(a+b+1+1:Nat)=t-↑(b+1:Nat)-↑(a+1:Nat) by omega]
  omega

theorem rectGauss (a b : Nat) : rect a b=gauss (a+b) b := by
  induction a generalizing b with
  | zero =>
    simp only [rect,Nat.zero_add,divide,clearDivide _ unitLow,gaussTop]
  | succ a ih =>
    induction b with
    | zero =>
      simp only [rect,Nat.add_zero,divide,gauss]
      exact clearDivide _ unitLow
    | succ b jh =>
      funext t
      rw [rectStep,jh,ih,show a+1+(b+1)=a+1+b+1 by omega,gauss,
        show a+1+b=a+(b+1) by omega]

theorem rectDelta (a b : Nat) :
    delta (a+1) (rect (a+1) b) = delta (a+b+1) (rect a b) := by
  unfold rect
  rw [deltaClear,topDivide _ (divideLow _ unitLow),show a+1+b=a+b+1 by omega,clear]

def W (d i : Nat) := delta i (delta i (gauss (d+d+1) (d-i)))

theorem Wlow (d i : Nat) : low (W d i) := deltaLow _ (deltaLow _ (gaussLow _ _))

theorem clearY (d i : Nat) (h : i≤d) :
    clear (d+d) (Y d i)=delta i (delta i (rect (d+i) (d-i))) := by
  unfold rect
  rw [YV,←deltaClear,←deltaClear,show d+i+(d-i)=d+d by omega]
  rfl

theorem Wdelta (d i : Nat) (h : i≤d) :
    delta (d+1+i) (W d i) = delta (d+d+1) (clear (d+d) (Y d i)) := by
  have e := rectGauss (d+i+1) (d-i)
  rw [show d+i+1+(d-i)=d+d+1 by omega] at e
  rw [W,←e,clearY _ _ h,deltaSwap,deltaSwap (d+1+i) i,
    show d+1+i=d+i+1 by omega,rectDelta,show d+i+(d-i)=d+d by omega,
    deltaSwap (d+d+1) i,deltaSwap (d+d+1) i]

#print axioms Wdelta
end OPAC.Durfee.PF
