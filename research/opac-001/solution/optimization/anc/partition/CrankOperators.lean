import Std
namespace OPAC.Crank.Op

abbrev S := Int → Int → Int
def low (f : S) := ∀ n : Int, n<0 → ∀ i, f n i=0
def periodic (p : Int) (f : S) := ∀ n i, f n (i-p)=f n i
def atom (z q : Int) (f : S) : S := fun n i => f n i - f (n-q) (i-z)
def E (z : Int) : Nat → S → S
| 0,f => f
| k+1,f => atom z (k+1:Nat) (E z k f)

theorem atomSwap (a q b r : Int) (f : S) :
    atom a q (atom b r f) = atom b r (atom a q f) := by
  funext n i
  simp only [atom]
  rw [show n-q-r=n-r-q by omega,show i-a-b=i-b-a by omega]
  omega
theorem swapAtom (a q z : Int) (k : Nat) (f : S) :
    atom a q (E z k f)=E z k (atom a q f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [E,E,atomSwap,ih]
theorem swapE (a b : Int) (k t : Nat) (f : S) :
    E a k (E b t f)=E b t (E a k f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [E,E,ih,swapAtom]
theorem lowAtom (z q : Int) (p : 0≤q) {f : S} (hf : low f) : low (atom z q f) := by
  intro n hn i
  rw [atom,hf n hn,hf _ (by omega)]
  rfl
theorem lowE (z : Int) (k : Nat) {f : S} (hf : low f) : low (E z k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact lowAtom _ _ (by omega) ih
theorem periodicAtom (p z q : Int) {f : S} (hf : periodic p f) :
    periodic p (atom z q f) := by
  intro n i
  unfold periodic at hf
  simp only [atom,hf,show i-p-z=i-z-p by omega]
theorem periodicE (p z : Int) (k : Nat) {f : S} (hf : periodic p f) : periodic p (E z k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact periodicAtom _ _ _ ih
end OPAC.Crank.Op
