import Tables
namespace OPAC.Port
open Lattice (D Q)
set_option maxHeartbeats 1500000
theorem modQ (a b m : Int) : Q a b%m=Q (a%m) (b%m)%m := by
  unfold Q
  simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]
theorem modD (a b m : Int) : D a b%m=D (a%m) (b%m)%m := by
  unfold D
  simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]
def five (a : Int) : Fin 5 := ⟨(a%5).toNat,by omega⟩
def seven (a : Int) : Fin 7 := ⟨(a%7).toNat,by omega⟩
@[simp] theorem fval (a : Int) : ((five a).val:Int)=a%5 := by unfold five;simp;omega
@[simp] theorem sval (a : Int) : ((seven a).val:Int)=a%7 := by unfold seven;simp;omega
theorem modTest (s : Bool) (a b v : Int) : testH s a b v=testH s (a%p s) (b%p s) v := by
  funext x
  rcases x with _|⟨l,e,t,d⟩
  · rfl
  cases s <;> cases t <;> simp only [testH,p,↓reduceIte,Bool.false_eq_true,Tiles.degree] <;>
    congr 1 <;> first | omega | (apply propext;omega)
theorem universalH (s q : Bool) (a b n v : Int) (h : good s n)
    (g : geo (2*(n+inc s)) (q,a,b)) (k : s=true ∨ q=true) :
    balancedH s q (decide (a=b)) a b (v%p s) := by
  have r : ht s (decide (a=b)) a b (v%p s)=ht s (decide (a=b)) (a%p s) (b%p s) (v%p s) := by
    funext x;unfold ht;rw [modTest s a b,modTest s b a]
  unfold balancedH;rw [r];change balancedH s q (decide (a=b)) (a%p s) (b%p s) (v%p s)
  cases s
  · have w : q=true := by simp at k;exact k
    subst q
    simp [geo,Cell.rawP,good,inc] at g h
    have e : Q (five a).val (five b).val % 5=0 := by simp only [fval,←modQ];omega
    have z := H5 _ _ e (five v)
    simp only [fval] at z
    by_cases l : a=b
    · subst b;simpa [p] using z.2 rfl
    · simpa [l,p] using z.1
  · have e : (if q then Q else D) (seven a).val (seven b).val %7=2 := by
      cases q <;> simp [geo,Cell.rawP,good,inc] at g h <;> simp only [sval,↓reduceIte,Bool.false_eq_true,←modQ,←modD] <;> omega
    obtain ⟨ne,z⟩ := H7 q _ _ e
    have l : a≠b := by intro r;subst b;contradiction
    simpa [l,p] using z (seven v)
end OPAC.Port
