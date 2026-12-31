import CrankRecurrence
namespace OPAC.Crank.JZ
abbrev U := Int → Int
def unit : U := fun n => if n=0 then 1 else 0
def geo (d : Nat) (f : U) : Nat → U
| 0,_ => 0
| k+1,n => if n<0 then 0 else f n + geo d f k (n-d)
def G (d : Nat) (f : U) (n : Int) := geo d f (n.toNat+1) n
def block : Nat → U → U
| 0,f => f
| 1,f => f
| r+2,f => G (r+2) (block (r+1) f)
def P (r : Nat) := block r unit
def PP (a b : Nat) := block a (P b)
def R (a b : Nat) := G 1 (PP a b)
def energy (u m : Nat) : Int := u*((u:Int)+m)+2*u+m
def H (u m : Nat) (n : Int) := R u (u+m) (n-energy u m)
def F (m : Nat) (n : Int) :=
  (if m=0 then 0 else P m (n-m)) +
    Fibre.total (List.range n.toNat) (fun j => H (j+1) m n)
def low (f : U) := ∀ n : Int, n<0 → f n=0
theorem Gneg (d : Nat) (f : U) {n : Int} (b : n<0) : G d f n=0 := by
  rw [G,geo,ite_eq_left b]
theorem Gstep (d : Nat) (f : U) (pd : 0<d) (n : Int) (l : 0≤n) :
    G d f n=f n+G d f (n-d) := by
  have a (k : Nat) (i : Int) (h : i<k) :
      geo d f k i=G d f i := by
    suffices t : ∀ j : Nat, i<j → geo d f k i=geo d f j i from t (i.toNat+1) (by omega)
    induction k generalizing i with
    | zero =>
      intro j _;cases j with
      | zero => rfl
      | succ => rw [geo,geo,ite_eq_left (by omega)]
    | succ k ih =>
      intro j z
      cases j with
      | zero => rw [geo,geo,ite_eq_left (by omega)]
      | succ j =>
        simp only [geo]
        split
        · rfl
        · rw [ih _ (by omega) j (by omega)]
  unfold G
  rw [geo,ite_eq_right (by omega),a _ _ (by omega)]
  rfl
end OPAC.Crank.JZ
