import CrankCompute
/-! Coefficients of the four crank quotients below 130. -/
namespace OPAC.Crank.Tail
open Fibre
noncomputable section
variable {n p b : Nat}

def quotient (v : 2≤n) (p b : Nat) := coeff (family v p b) (p/2) b

theorem widthPB (r : row p b n) : Fibre.width (p/2) b=↑(p*b:Nat) := by
  have a := r.small
  unfold Fibre.width
  rw [show 2*↑(p/2:Nat)+1=(p:Int) by omega,Int.natCast_mul]

theorem startPB (p b : Nat) : (start p b:Int)=↑(p/2:Nat)*b := by
  unfold start;rw [Nat.mul_comm,Int.natCast_mul]

theorem rowMin (r : row p b n) : 4≤n ∧ p≤2*n ∧ 0<b ∧ 1≤p*b := by
  rcases r with ⟨rfl,rfl|rfl,q⟩|⟨rfl,rfl,q⟩|⟨rfl,rfl,q⟩ <;> omega

theorem topFamily (v : 2≤n) (r : row p b n) (x : Port.Part n) : (family v p b).wt x≤n := by
  have a := topBound v x
  have y := rowMin r
  unfold family
  split
  · change modified p x≤n
    change crank x.val≤n at a
    unfold modified;split <;> try split <;> omega
    omega
  · exact a

theorem quotientOff (v : 2≤n) (r : row p b n) (j : Int) (l : n<j+start p b) :
    quotient v p b j=0 := by
  rw [startPB] at l
  exact coeffZero _ _ _ (by have := rowMin r;omega) _ (fun x => Int.lt_of_le_of_lt (topFamily v r x) l)

theorem qrec (v : 2≤n) (r : row p b n) (j : Int) :
    quotient v p b j=(family v p b).n (j+start p b) -
      (family v p b).n (j+start p b+b)+quotient v p b (j+↑(p*b:Nat)) := by
  unfold quotient
  rw [startPB,←widthPB r]
  exact recursion _ _ _ (by have := rowMin r;omega) _

theorem qsumSpec (v : 2≤n) (r : row p b n) (l : n<130)
    (k m : Nat) (u : n<m+k) :
    qsum p b n k m=quotient v p b ((m:Int)-start p b) := by
  have a := rowMin r
  induction k generalizing m with
  | zero => rw [qsum,quotientOff v r _ (by omega)]
  | succ k ih =>
    rw [qsum]
    split
    · rw [quotientOff v r _ (by omega)]
    · rw [wtSpec v l,wtSpec v l,ih _ (by omega),qrec v r (↑m-start p b),
        Int.sub_add_cancel,Int.natCast_add,Int.natCast_add,
        show (m:Int)+↑(p*b:Nat)-start p b=m-start p b+↑(p*b:Nat) by omega]

theorem cSpec (v : 2≤n) (r : row p b n) (l : n<130) (j : Nat) :
    c p b n j=quotient v p b j := by
  rw [c,qsumSpec v r l _ _ (by omega),Int.natCast_add,Int.add_sub_cancel]

#print axioms cSpec
end
end OPAC.Crank.Tail
