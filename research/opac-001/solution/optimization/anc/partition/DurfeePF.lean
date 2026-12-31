import Std

/-! Operators for the partial fractions in Durfee rank multiplicities.
Here energies have their ordinary integer values, with no doubling. -/
namespace OPAC.Durfee.PF
abbrev Series := Int → Int
def low (f : Series) := ∀ n : Int, n<0 → f n=0
def unit : Series := fun n => if n=0 then 1 else 0
def delta (k : Nat) (f : Series) : Series := fun n => f n - f (n-k)
def clear : Nat → Series → Series
| 0,f => f
| d+1,f => delta (d+1) (clear d f)
def gauss : Nat → Nat → Series
| 0,j => fun n => if j=0 ∧ n=0 then 1 else 0
| _+1,0 => unit
| a+1,j+1 => fun n => gauss a j n + gauss a (j+1) (n-↑(j+1:Nat))
def g (i : Nat) := delta i (delta i (gauss 11 (5-i)))

def geometric (k : Nat) (f : Series) : Nat → Series
| 0,_ => 0
| t+1,n => if n<0 then 0 else f n + geometric k f t (n-k)
def inv (k : Nat) (f : Series) : Series := fun n => geometric k f (n.toNat+1) n
def divide : Nat → Series → Series
| 0,f => f
| d+1,f => inv (d+1) (divide d f)
def Y (d i : Nat) := divide (d+i) (divide (d-i) (delta i (delta i unit)))

theorem invLow (k : Nat) (f : Series) : low (inv k f) := by
  intro n h;rw [inv,geometric,ite_eq_left h]
theorem divideLow (k : Nat) {f : Series} (h : low f) : low (divide k f) := by
  cases k with
  | zero => exact h
  | succ => exact invLow _ _
theorem unitLow : low unit := by intro n h;rw [unit,ite_eq_right (by omega)]
theorem deltaLow (k : Nat) {f : Series} (h : low f) : low (delta k f) := by
  intro n v;rw [delta,h _ v,h _ (by omega),Int.sub_zero]
theorem clearLow (k : Nat) {f : Series} (h : low f) : low (clear k f) := by
  induction k with
  | zero => exact h
  | succ k ih => exact deltaLow _ ih
theorem Ylow (d i : Nat) : low (Y d i) :=
  divideLow _ (divideLow _ (deltaLow i (deltaLow i unitLow)))

theorem cancel (k : Nat) (p : 0<k) {f : Series} (l : low f) : delta k (inv k f)=f := by
  have stable (a b : Nat) (n : Int) (h : n<a) (g : n<b) :
      geometric k f a n=geometric k f b n := by
    induction a generalizing b n with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => rw [geometric,geometric,ite_eq_left (by omega)]
    | succ a ih =>
      cases b with
      | zero => rw [geometric,geometric,ite_eq_left (by omega)]
      | succ b =>
        simp only [geometric]
        split
        · rfl
        · rw [ih b _ (by omega) (by omega)]
  funext n
  by_cases h : n<0
  · rw [delta,invLow _ _ _ h,invLow _ _ _ (by omega),l n h,Int.sub_zero]
  rw [delta,inv,geometric,ite_eq_right h,inv,stable n.toNat ((n-k).toNat+1) (n-k)
    (by omega) (by omega)]
  omega

theorem deltaSwap (k j : Nat) (f : Series) : delta k (delta j f)=delta j (delta k f) := by
  funext n
  simp only [delta]
  rw [show n-k-j=n-j-k by omega];omega

theorem deltaClear (k d : Nat) (f : Series) : delta k (clear d f)=clear d (delta k f) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [clear,clear,deltaSwap,ih]

theorem clearDivide (k : Nat) {f : Series} (h : low f) : clear k (divide k f)=f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clear,divide,deltaClear,cancel _ (by omega) (divideLow _ h),ih]

theorem Yclear (d i : Nat) :
    clear (d-i) (clear (d+i) (Y d i))=delta i (delta i unit) := by
  have l := deltaLow i (deltaLow i unitLow)
  rw [Y,clearDivide _ (divideLow _ l),clearDivide _ l]

#print axioms Yclear
end OPAC.Durfee.PF
