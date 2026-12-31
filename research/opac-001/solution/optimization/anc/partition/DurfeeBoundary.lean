import DurfeeModes

/-! The partial fractions at the rank-zero boundary.
Successive summands telescope after multiplication by 1-q^{d-1}. -/
namespace OPAC.Durfee.PF

private theorem splitMode (d k : Nat) (h : k<d) (f : Series) (s : Int) :
    delta (d-1) (delta (k+1) (delta (k+1) f)) s +
    delta (d-1) (delta (k+1) (delta (k+1) f)) (s-↑(k+1:Nat)) =
    delta k (delta (k+1) (delta (d+(k+1)) f)) s +
    delta (k+1) (delta (k+2) (delta (d-(k+1)) f)) (s-k) := by
  simp only [delta]
  grind

def boundary (d k : Nat) : Series := fun t =>
  terms (Y d) k (-1) (t-1)+terms (Y d) k 0 (t-1)

theorem boundaryLow (d k : Nat) : low (boundary d k) := by
  intro t h
  induction k with
  | zero => rfl
  | succ k ih =>
    have := triGe k
    simp only [boundary,terms, Int.mul_neg,Int.mul_one,Int.mul_zero,
      Ylow d (k+1) (t-1-(-↑(k+1:Nat))-tri k) (by omega),
      Ylow d (k+1) (t-1-0-tri k) (by omega),Int.add_zero]
    exact ih

theorem boundaryStep (d k : Nat) (t : Int) :
    boundary d (k+1) t = boundary d k t +
    eps k * (Y d (k+1) (t-tri k+k) + Y d (k+1) (t-tri k+k-↑(k+1:Nat))) := by
  simp only [boundary,terms,Int.mul_neg,Int.mul_one,Int.mul_zero,Int.mul_add]
  rw [show t-1-(-↑(k+1:Nat))-tri k = t-tri k+k by omega,
      show t-1-0-tri k=t-tri k+k-↑(k+1:Nat) by omega]
  omega

private theorem boundaryStepD (d k : Nat) (h : k<d) (t : Int) :
    delta (d-1) (boundary d (k+1)) t = delta (d-1) (boundary d k) t +
    eps k * (delta k (delta (k+1) (delta (d-k) (V d k))) (t-tri k+k) +
      delta (k+1) (delta (k+2) (delta (d-(k+1)) (V d (k+1)))) (t-tri k)) := by
  have z := splitMode d k h (V d (k+1)) (t-tri k+k)
  rw [show t-tri k+k-k=t-tri k by omega] at z
  rw [Vnext d k h,←z,←YV]
  simp only [delta,boundaryStep d k]
  rw [show t-↑(d-1:Nat)-tri k+k=t-tri k+k-↑(d-1:Nat) by omega,
      show t-tri k+k-↑(d-1:Nat)-↑(k+1:Nat)=t-tri k+k-↑(k+1:Nat)-↑(d-1:Nat) by omega]
  simp only [Int.mul_add,Int.mul_sub]
  omega

theorem boundaryDelta (d k : Nat) (h : k≤d) (t : Int) :
    delta (d-1) (boundary d k) t =
    -eps k * delta k (delta (k+1) (delta (d-k) (V d k))) (t-tri k+k) := by
  induction k with
  | zero => rw [deltaZero,Int.mul_zero];rfl
  | succ k ih =>
    rw [boundaryStepD d k h,ih (by omega),eps,Int.neg_neg,tri,
        show t-(tri k+k+1)+↑(k+1:Nat)=t-tri k by omega,Int.mul_add,Int.neg_mul,show k+1+1=k+2 by rfl]
    omega

theorem boundaryZero (d : Nat) (h : 2≤d) : boundary d d=fun _ => 0 := by
  apply deltaEq (show 0<d-1 by omega) (boundaryLow _ _) (by intro n l;rfl)
  funext t
  rw [boundaryDelta _ _ (by omega),Nat.sub_self,deltaZero]
  simp [delta]

theorem boundaryOne : boundary 1 1=unit := by
  have p : boundary 1 1=fun t => Y 1 1 t + Y 1 1 (t-1) := by
    funext n
    rw [boundaryStep]
    simp [boundary,terms,eps,tri]
  apply clearEq (k:=2) (boundaryLow 1 1) unitLow
  have e : clear 2 (Y 1 1)=delta 1 (delta 1 unit) := Yclear 1 1
  rw [p,clearAdd,clearShift,e]
  funext n
  simp only [clear,delta]
  grind

#print axioms boundaryZero
#print axioms boundaryOne
end OPAC.Durfee.PF
