import Std
namespace OPAC
def tri (m : Int) := m*(m-1)/2

theorem productEven (x : Int) : x*(x-1) = 2*tri x := by
  unfold tri
  have g : x=2*(x/2) ∨ x=2*(x/2)+1 := by omega
  rcases g with e|e
  · have k : x*(x-1) = 2*((x/2)*(x-1)) := by
      calc
        _ = (2*(x/2))*(x-1) := congrArg (fun a => a*(x-1)) e
        _ = _ := by grind
    omega
  · have k : x*(x-1) = 2*(x*(x/2)) := by
      calc
        _ = x*(2*(x/2)) := congrArg (fun a => x*a) (by omega)
        _ = _ := by grind
    omega

theorem strictTri {x y : Int} (h : x<y) (q : y≤0) : tri y < tri x := by
  have hh := Int.mul_pos (show 0<y-x by omega) (show 0<1-x-y by omega)
  have eq : (y-x)*(1-x-y) = x*(x-1)-y*(y-1) := by grind
  rw [eq,productEven,productEven] at hh
  omega

theorem progression (m n z : Int) (hm : m ≤ 0) :
    ((n%5=4 ∧ (m%5=2 ∨ m%5=4) ∧ n+1=z+tri m ∧ m ≠ -1) →
      z<n ∧ z%5=4) ∧
    ((n%7=5 ∧ (m%7=3 ∨ m%7=5) ∧ n+3=z+tri m ∧ m ≠ -2) →
      z<n ∧ z%7=5) := by
  have g := productEven m
  constructor
  · rintro ⟨_,r,_,_⟩
    have := strictTri (x:=m) (y:=-1) (by omega) (by omega)
    have one : tri (-1) = 1 := by decide
    have mod : m*(m-1)%5=2 := by rw [Int.mul_emod,Int.sub_emod]; rcases r with r|r <;> rw [r] <;> decide
    omega
  · rintro ⟨_,r,_,_⟩
    have := strictTri (x:=m) (y:=-2) (by omega) (by omega)
    have three : tri (-2)=3 := by decide
    have mod : m*(m-1)%7=6 := by rw [Int.mul_emod,Int.sub_emod]; rcases r with r|r <;> rw [r] <;> decide
    omega
#print axioms progression
end OPAC
