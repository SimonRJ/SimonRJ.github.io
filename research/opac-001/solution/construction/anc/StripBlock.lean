import Std
namespace Strip
-- Coordinates within a selected block, starting at zero.
def turn (h x : Int) := if x<h then x+h+1 else x-h
def mirror (h x : Int) := 2*h-x
def walk (h x : Int) : Nat → Int
| 0 => x
| k+1 => turn h (walk h x k)

theorem laws {h x : Int} (b : 1≤h) (r : 0≤x ∧ x≤2*h) :
    (0≤turn h x ∧ turn h x≤2*h) ∧
    (2*(turn h x-x))%(2*h+1)=1 ∧
    turn h (mirror h (turn h x))=mirror h x := by
  have u : 1%(2*h+1)=1 := Int.emod_eq_of_lt (by omega) (by omega)
  have a : (2*(turn h x-x))%(2*h+1)=1 := by
    unfold turn;split
    · rw [show 2*(x+h+1-x)=1+(2*h+1) by omega,Int.add_emod_right,u]
    · rw [show 2*(x-h-x)=1-(2*h+1) by omega,Int.sub_emod_right,u]
  refine ⟨?_,a,?_⟩
  · unfold turn;split <;> omega
  · unfold mirror turn;grind

theorem path {h x : Int} (b : 1≤h) (r : 0≤x ∧ x≤2*h) (k : Nat) :
    (0≤walk h x k ∧ walk h x k≤2*h) ∧
    (2*(walk h x k-x))%(2*h+1)=(k:Int)%(2*h+1) := by
  induction k with
  | zero => simp [walk,r]
  | succ k ih =>
    have t := laws b ih.1
    rw [walk]
    refine ⟨t.1,?_⟩
    rw [show 2*(turn h (walk h x k)-x)=2*(walk h x k-x)+2*(turn h (walk h x k)-walk h x k) by omega,
        Int.add_emod,ih.2,t.2.1,Int.natCast_succ,Int.emod_add_emod]

theorem period {h x : Int} (b : 1≤h) (r : 0≤x ∧ x≤2*h) (k : Nat) :
    walk h x k=x ↔ (k:Int)%(2*h+1)=0 := by
  obtain ⟨u,t⟩ := path b r k
  rw [←t]
  constructor
  · intro e;simp [e]
  · intro e
    let d := walk h x k-x
    have dvd : (2*h+1) ∣ 2*d := Int.dvd_of_emod_eq_zero e
    have mul : (2*h+1) ∣ h*(2*d) := Int.dvd_mul_of_dvd_right dvd
    have other : (2*h+1) ∣ (2*h+1)*d := Int.dvd_mul_right _ _
    have q := Int.dvd_sub other mul
    rw [Int.add_mul,Int.one_mul,Int.mul_comm 2 h,Int.mul_assoc,show h*(2*d)+d-h*(2*d)=d by omega] at q
    rw [Int.mul_comm h 2] at q
    have v : d%(2*h+1)=0 := Int.emod_eq_zero_of_dvd q
    by_cases z : 0≤d
    · rw [Int.emod_eq_of_lt z (by unfold d;omega)] at v;unfold d at *;omega
    · have w : (d+(2*h+1))%(2*h+1)=0 := by rw [Int.add_emod_right,v]
      rw [Int.emod_eq_of_lt (by unfold d;omega) (by omega)] at w;unfold d at *;omega
#print axioms laws
#print axioms period
end Strip
