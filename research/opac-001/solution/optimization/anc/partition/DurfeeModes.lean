import DurfeePF
import VariationDurfee

/-! The algebra of the partial fractions, over integer coefficient sequences.
All cancellations take place on series supported in nonnegative degrees. -/
namespace OPAC.Durfee.PF

theorem deltaEq {k : Nat} (p : 0<k) {f g : Series} (l : low f) (h : low g)
    (e : delta k f=delta k g) : f=g := by
  suffices ∀ t : Nat, ∀ n : Int, n<t → f n=g n from
    funext fun n => this (n.toNat+1) n (by omega)
  intro t
  induction t with
  | zero => intro n v; rw [l _ (by omega),h _ (by omega)]
  | succ t ih =>
    intro n v
    have a := congrFun e n
    unfold delta at a
    rw [ih (n-k) (by omega)] at a
    omega

theorem clearEq {k : Nat} {f g : Series} (l : low f) (h : low g)
    (e : clear k f=clear k g) : f=g := by
  induction k with
  | zero => exact e
  | succ k ih => exact ih (deltaEq (by omega : 0<k+1) (clearLow k l) (clearLow k h) e)

theorem clearSwap (k j : Nat) (f : Series) : clear k (clear j f)=clear j (clear k f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [clear,clear,ih,deltaClear]

theorem deltaDivide (k d : Nat) {f : Series} (l : low f) :
    delta k (divide d f)=divide d (delta k f) := by
  apply clearEq (k:=d) (deltaLow _ (divideLow _ l)) (divideLow _ (deltaLow _ l))
  rw [←deltaClear,clearDivide _ l,clearDivide _ (deltaLow k l)]

theorem topDivide (k : Nat) {f : Series} (l : low f) :
    delta (k+1) (divide (k+1) f)=divide k f := by
  rw [divide,cancel _ (by omega) (divideLow _ l)]

theorem clearSub (k : Nat) (f g : Series) :
    clear k (fun n => f n - g n)=fun n => clear k f n - clear k g n := by
  induction k with
  | zero => rfl
  | succ k ih => funext n; simp only [clear,ih,delta]; omega

theorem clearAdd (k : Nat) (f g : Series) :
    clear k (fun n => f n + g n)=fun n => clear k f n + clear k g n := by
  induction k with
  | zero => rfl
  | succ k ih => funext n; simp only [clear,ih,delta]; omega

theorem clearShift (k : Nat) (f : Series) (s : Int) :
    clear k (fun n => f (n-s))=fun n => clear k f (n-s) := by
  induction k with
  | zero => rfl
  | succ k ih => funext n; simp only [clear,ih,delta];rw [show n-k.succ-s=n-s-k.succ by omega]

theorem clearConst (k : Nat) (f : Series) (s : Int) :
    clear k (fun n => s*f n)=fun n => s*clear k f n := by
  induction k with
  | zero => rfl
  | succ k ih => funext n; simp only [clear,ih,delta,Int.mul_sub]

theorem clearZero (k : Nat) : clear k (fun _ => 0)=fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [clear,ih];rfl

theorem deltaZero (f : Series) : delta 0 f=fun _ => 0 := by
  funext n;simp [delta]

def V (d i : Nat) := divide (d+i) (divide (d-i) unit)

theorem Vlow (d i : Nat) : low (V d i) := divideLow _ (divideLow _ unitLow)

theorem YV (d i : Nat) : Y d i=delta i (delta i (V d i)) := by
  unfold V Y
  rw [deltaDivide _ _ (divideLow _ unitLow),deltaDivide _ _ unitLow,
    deltaDivide _ _ (divideLow _ (deltaLow _ unitLow)), deltaDivide _ _ (deltaLow _ unitLow)]

theorem Vnext (d i : Nat) (h : i<d) :
    delta (d-i) (V d i) = delta (d+(i+1)) (V d (i+1)) := by
  unfold V
  rw [deltaDivide _ _ (divideLow _ unitLow),show d-i=d-(i+1)+1 by omega,
    topDivide _ unitLow,←Nat.add_assoc,topDivide _ (divideLow _ unitLow)]

theorem Ydown (d i : Nat) (h : i≤d) :
    delta (d+1-i) (delta (d+1+i) (Y (d+1) i)) = Y d i := by
  unfold Y
  have l := deltaLow i (deltaLow i unitLow)
  rw [show d+1+i=d+i+1 by omega,topDivide _ (divideLow _ l),
    deltaDivide _ _ (divideLow _ l),show d+1-i=d-i+1 by omega,topDivide _ l]

def tri : Nat → Int
| 0 => 0
| k+1 => tri k + k + 1

def eps : Nat → Int
| 0 => 1
| k+1 => -eps k

def terms (u : Nat → Series) : Nat → Int → Series
| 0,_ => fun _ => 0
| k+1,m => fun t => terms u k m t + eps k * u (k+1) (t-↑(k+1:Nat)*m-tri k)

theorem triGe (k : Nat) : (k:Int)≤tri k := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih => rw [tri];omega

theorem termsLow (u : Nat → Series) (k : Nat) (l : ∀ i : Nat, low (u i))
    (m : Int) (v : 0≤m) : low (terms u k m) := by
  intro t h
  induction k with
  | zero => rfl
  | succ k ih =>
    have w := Int.mul_nonneg (show (0:Int)≤↑(k+1:Nat) by omega) v
    have := triGe k
    simp only [terms,ih,l (k+1) (t-↑(k+1:Nat)*m-tri k) (by omega),Int.mul_zero,Int.add_zero]

theorem termsCongr {u v : Nat → Series} (k : Nat)
    (h : ∀ i, 1≤i → i≤k → u i=v i) (m : Int) : terms u k m=terms v k m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms,terms,ih (fun i a b => h i a (by omega)),h _ (by omega) (by omega)]

theorem clearTerms (k : Nat) (u : Nat → Series) (d : Nat) (m : Int) :
    clear k (terms u d m)=terms (fun i => clear k (u i)) d m := by
  induction d with
  | zero => exact clearZero k
  | succ d ih =>
    rw [terms,terms,clearAdd,ih,clearConst,clearShift k (fun t => u (d+1) (t-tri d)) (↑(d+1:Nat)*m),clearShift]

#print axioms Ydown
end OPAC.Durfee.PF
