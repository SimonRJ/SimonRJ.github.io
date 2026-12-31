import Tail
/-! Necessity of the test from the numbers of intervals and exceptional copies alone. -/
namespace OPAC.Variation.Perm
/-- Suppose `C i` intervals and `T i` exceptional copies are centred at `i`, that `T` is
symmetric, and that the central copies can hold `s` fixed objects. Then `T` is at least
the defect at each centre and the test holds. -/
theorem fromCounts {B C T : Int → Int} {s : Int} (c : ∀ i, 0≤C i) (t : ∀ i, 0≤T i)
    (sy : ∀ i, T (-i)=T i) (e : ∀ i, B i=C i+T (i-1)-T i+T (i+1)) (z : s≤C 0+T 0) :
    (∀ i, defect B s i≤T i) ∧ Test B s := by
  have one : T (-1)=T 1 := sy 1
  have e0 := e 0
  simp only [show (0:Int)-1= -1 by decide,Int.zero_add] at e0
  have c0 := c 0
  have t0 := t 0
  have t1 := t 1
  have low : ∀ i, defect B s i≤T i := by
    intro i
    have := c i;have := t i;have := t (i-1);have := t (i+1);have := e i
    unfold defect;split
    · subst i;omega
    · omega
  -- where the defect is positive, the excess covers each neighbour
  have pos : ∀ i, 0<defect B s i → T (i-1)≤T i-defect B s i ∧ T (i+1)≤T i-defect B s i := by
    intro i a
    have := c i;have := t (i-1);have := t (i+1);have := e i
    unfold defect at a ⊢
    split at a
    · subst i
      simp only [show (0:Int)-1= -1 by decide,Int.zero_add,ite_true] at *
      omega
    · rename_i n
      rw [ite_eq_right n];omega
  have nn : ∀ i, 0≤defect B s i := by intro i;unfold defect;omega
  refine ⟨low,?_,?_⟩
  · intro i
    have := c i;have := e i;have := low i;have := low (i-1);have := low (i+1)
    have := nn i;have := nn (i-1);have := nn (i+1);have := t (i-1);have := t (i+1);have := t i
    have a := pos (i-1)
    have b := pos (i+1)
    rw [show i-1+1=i by omega] at a
    rw [show i+1-1=i by omega] at b
    have k : 0≤B i+defect B s i := by
      unfold defect;split
      · subst i;omega
      · omega
    unfold rest
    by_cases x : 0<defect B s (i-1)
    · have := a x;omega
    · by_cases y : 0<defect B s (i+1)
      · have := b y;omega
      · omega
  · have a := pos 1
    have b := low 1
    have d := low 0
    have k : s≤B 0+2*defect B s 0 := by simp only [defect,ite_true];omega
    have a' := pos (-1)
    have b' := low (-1)
    have := nn (-1)
    have := nn 0
    have := nn 1
    simp only [show (1:Int)-1=0 by decide] at a
    simp only [show (-1:Int)+1=0 by decide] at a'
    unfold rest
    simp only [show (0:Int)-1= -1 by decide,Int.zero_add]
    by_cases x : 0<defect B s 1 <;> by_cases y : 0<defect B s (-1)
    · have := a x;have := a' y;omega
    · have := a x;omega
    · have := a' y;omega
    · omega
#print axioms fromCounts
end OPAC.Variation.Perm
