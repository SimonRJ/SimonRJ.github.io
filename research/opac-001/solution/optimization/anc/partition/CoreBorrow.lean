import CoreConvex
namespace OPAC.Core.Charges
open List

/-- The sum w of a mixed-sign theta pair contributes w(w-1) to
the energy. A shift by two lets an empty partition borrow a unit
without moving either BG-rank or parity. -/
def shiftW (w : Int) := if w≤0 then w+2 else w-2
def indexW (w : Int) := (if w≤0 then -w else w-1).toNat
def borrow (w : Int) : Shape → Int × Shape
| [] => (shiftW w,List.replicate (indexW w) 2)
| x::s => (w,(x+1)::s)

theorem twos (n : Nat) : IsPart (List.replicate n 2) := by
  suffices h : Valid 2 (List.replicate n 2) from (cap h).1
  induction n with
  | zero => trivial
  | succ n ih => rw [List.replicate_succ];exact ⟨by decide,by decide,ih⟩

def residualW (w : Int) := w*(w-1)
theorem borrow_spec (w : Int) (s : Shape) (v : IsPart s) (n : 1∉s) :
    let y := borrow w s
    IsPart y.2 ∧ 1∉y.2 ∧ y.1%2=w%2 ∧
    residualW y.1+2*y.2.sum=residualW w+2*s.sum+2 ∧
    (s≠[] → y.1=w) := by
  cases s with
  | nil =>
    simp only [borrow,List.sum_nil,List.sum_replicate_nat]
    refine ⟨twos _,by simp,?_,?_,by simp⟩
    · unfold shiftW; split <;> omega
    · unfold shiftW indexW residualW
      split
      · rw [Int.natCast_mul,Int.toNat_of_nonneg (by omega)]
        simp;grind
      · rw [Int.natCast_mul,Int.toNat_of_nonneg (by omega)]
        simp;grind
  | cons x l =>
    obtain ⟨h,_,p⟩ := v
    simp at n
    simp only [borrow,List.sum_cons]
    exact ⟨⟨by omega,Nat.le_refl _,mono p (by omega)⟩,by simp [n.2];omega,True.intro,by omega,by simp⟩

theorem evenW (w z : Int) (p : w%2=z%2) (e : residualW w=residualW z) : w=z := by
  have h : (w-z)*(w+z-1)=0 := by unfold residualW at e;grind
  have := Int.mul_eq_zero.mp h
  omega

theorem borrow_inj {w z : Int} {s t : Shape} (v : IsPart s) (n : 1∉s)
    (u : IsPart t) (m : 1∉t) (e : borrow w s=borrow z t) : w=z ∧ s=t := by
  cases s with
  | nil =>
    cases t with
    | nil =>
      have a := borrow_spec w [] v n
      have b := borrow_spec z [] u m
      rw [e] at a
      exact ⟨evenW w z (by omega) (by omega),rfl⟩
    | cons x l =>
      have h := u.1
      simp at m
      have f : x+1∈(borrow w []).2 := by rw [e];simp [borrow]
      simp [borrow] at f
      omega
  | cons x l =>
    cases t with
    | nil =>
      have h := v.1
      simp at n
      have f : x+1∈(borrow z []).2 := by rw [←e];simp [borrow]
      simp [borrow] at f
      omega
    | cons y r =>
      simp [borrow] at e
      simp [e]

#print axioms borrow_spec
#print axioms borrow_inj
end OPAC.Core.Charges
