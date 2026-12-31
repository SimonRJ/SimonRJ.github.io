import Certificates
namespace OPAC.Grid

-- At one pair of prefix forks, round equal outgoing bits down and
-- distinct outgoing bits up. The four cells have exact integer margins.
def corner (same : Bool) (m x y : Nat) : Nat :=
  if same then x*y/m else (x*y+m-1)/m

theorem sym (s : Bool) (m x y : Nat) : corner s m x y=corner s m y x := by
  unfold corner; rw [Nat.mul_comm x y]

private theorem pair {m x y z : Nat} (a : x≤m) (b : y+z=m) :
    x*y/m+(x*z+m-1)/m=x := by
  by_cases u : m=0
  · rw [u]; have : x=0 := by omega
    simp [this]
  have p : 0<m := by omega
  have v : x*y+x*z=x*m := by rw [← Nat.mul_add,b]
  have l := Nat.div_mul_le_self (x*y) m
  have r := Nat.lt_div_mul_add (a:=x*y) p
  have h : x*y/m ≤ x := Nat.le_of_mul_le_mul_right (by omega) p
  have w : (x*z+m-1)/m=x-x*y/m := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul];omega
    · rw [Nat.add_mul,Nat.sub_mul,Nat.one_mul];omega
  rw [w];omega

theorem marginal (s : Bool) {m x y z : Nat} (a : x≤m) (b : y+z=m) :
    corner s m x y + corner (!s) m x z=x := by
  cases s with
  | true => exact pair a b
  | false => rw [Nat.add_comm];exact pair a ((Nat.add_comm _ _).trans b)

theorem bounds (s : Bool) {m x y : Nat} (a : x≤m) (b : y≤m) :
    corner s m x y≤x ∧ corner s m x y≤y := by
  constructor
  · exact Nat.le.intro (marginal s a (Nat.add_sub_of_le b))
  · rw [sym];exact Nat.le.intro (marginal s b (Nat.add_sub_of_le a))

theorem unit (s : Bool) (x y : Nat) : corner s 1 x y=x*y := by
  cases s <;> simp [corner]
theorem zero (s : Bool) (x y : Nat) : corner s 0 x y=0 := by
  cases s <;> simp [corner]

#print axioms sym
#print axioms marginal
#print axioms bounds
end OPAC.Grid
