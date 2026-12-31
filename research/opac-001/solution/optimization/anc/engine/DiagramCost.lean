import Orientation
import RootRoute
namespace OPAC.Engine
open Crank PartitionDP
-- Charges for the two linear passes in each transpose step.
def transWork : Nat → Shape → Nat
| 0,_ => 1
| _+1,[] => 1
| k+1,x@(_::_) => 2*x.length+2+transWork k (cut x)

theorem cutLen (x : Shape) : (cut x).length≤x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [cut];split <;> simp <;> omega

theorem transBound (x : Shape) (d n : Nat) (h : x.length≤n) :
    transWork d x≤1+d*(2*n+2) := by
  induction d generalizing x with
  | zero => simp [transWork]
  | succ d ih =>
    cases x with
    | nil => simp [transWork]
    | cons a l =>
      have z := ih _ (Nat.le_trans (cutLen _) h)
      rw [transWork,Nat.succ_mul d];omega

theorem cwBound (x : Shape) (n : Nat) (a : x.length≤n) (b : width x≤n) :
    transWork (width x) x≤1+n*(2*n+2) := by
  exact Nat.le_trans (transBound _ _ _ a) (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _)

def splitWork (x : Shape) :=
  let u := ones x
  let a := strip x
  let z := upper u a
  let y := cut z
  2*x.length+3*a.length+2*z.length+transWork (width y) y+
    2*(conjugate y).length+10

def joinWork : Data → Nat
| .edge u a _ => a.length+u+3
| .core u a v b e =>
   let y := Crank.add b e
   b.length+e+transWork (width y) y+3*v+2*a.length+u+10

def conversion (n : Nat) := 1+n*(2*n+2)+9*n+10

theorem splitBound {x : Shape} (h : IsPart x) :
    splitWork x ≤ conversion x.sum := by
  let u := ones x
  let a := strip x
  let z := upper u a
  let y := cut z
  have l := RankPath.lengthBound _ h
  have v : width x≤x.sum := by cases x <;> simp [width]
  have p : a.length≤x.length := by unfold a strip;apply List.length_filter_le
  have t : z.length≤a.length := by unfold z upper;rw [List.length_map];apply List.length_filter_le
  have r : y.length≤z.length := cutLen _
  have w := (splitSpec (stripSpec h).1 u).1
  have s : Valid (width x-u-1) y := (cutSpec w).1
  obtain ⟨is,b⟩ := cap s
  have g := (conjAux _ _ is rfl).2.2.1
  have c := cwBound y x.sum (by omega) (by omega)
  change 2*x.length+3*a.length+2*z.length+transWork (width y) y+2*(conjugate y).length+10 ≤ _
  unfold conversion;omega

theorem joinBound {d : Data} (h : d.ok) : joinWork d ≤ conversion d.size := by
  cases d with
  | edge u a b =>
    have l := RankPath.lengthBound _ (cap h.2.1).1
    simp only [joinWork,conversion,Data.size];omega
  | core u a v b e =>
    obtain ⟨p,s,q,t⟩ := h
    have x := RankPath.lengthBound _ (cap s.1).1
    have y := RankPath.lengthBound _ (cap t.1).1
    have g : (Crank.add b e).length=b.length+e := by simp [Crank.add]
    have bnd : width (Crank.add b e)≤v := by
      apply (cap _).2
      exact (addSpec t q e).1
    have w := cwBound (Crank.add b e) (u*v+u+v+a.sum+b.sum+e) (by omega) (by omega)
    simp only [joinWork,conversion,Data.size];omega
#print axioms joinBound
#print axioms splitBound
end OPAC.Engine
