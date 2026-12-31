import TailBound

/-! A smaller address code for at most twelve hooks. Omit the digit at
index j. When j>1 use the vacant part j to store floor(d₁/j).
The omitted residue d₁ mod j follows from the total weight. -/
namespace OPAC.Tail

def compressed (d : Digits) (j : Nat) : Digits := fun i =>
  if i=1 then 0 else if i=j then d 1/j else d i

theorem dropTwo (d : Digits) (j : Nat) :
    blank (compressed d j) j=blank (blank d 1) j := by
  funext i
  by_cases e : i=j <;> simp [blank,compressed,e]

theorem omitted (d : Digits) (l j : Nat) (h : 1≤j) (b : j≤l) :
    wt (blank (compressed d j) j) l + d 1 + j*(blank d 1 j) = wt d l := by
  rw [dropTwo]
  have a := blankCost (blank d 1) j l h
  have c := blankCost d 1 l (by omega)
  rw [ite_eq_left b] at a
  rw [ite_eq_left (by omega),Nat.one_mul] at c
  omega

theorem compressedCost (d : Digits) (l j : Nat) (h : 1≤j) (b : j≤l) :
    wt (compressed d j) l + j*d j ≤ wt d l := by
  have u := omitted d l j h b
  have q := blankCost (compressed d j) j l h
  rw [ite_eq_left b] at q
  by_cases r : j=1
  · subst j
    rw [show blank d 1 1=0 by simp [blank],Nat.one_mul] at u
    rw [show compressed d 1 1=0 by simp [compressed],Nat.one_mul] at q
    rw [Nat.one_mul]
    omega
  · rw [show blank d 1 j=d j by simp [blank,r]] at u
    rw [show compressed d j j=d 1/j by simp [compressed,r]] at q
    have := Nat.div_add_mod (d 1) j
    omega

def expandDigit (u l j : Nat) (f : Digits) : Digits :=
  let w := u-wt (blank f j) l
  fun i => if i=1 then (if j=1 then w else j*f j + w%j)
    else if i=j then w/j-f j else f i

theorem undoCompress (d : Digits) (l j : Nat) (h : 1≤j) (b : j≤l) :
    expandDigit (wt d l) l j (compressed d j)=d := by
  have u := omitted d l j h b
  let w := wt d l - wt (blank (compressed d j) j) l
  have e : w=d 1+j*blank d 1 j := by unfold w;omega
  funext i
  change (if i=1 then (if j=1 then w else j*compressed d j j+w%j)
      else if i=j then w/j-compressed d j j else compressed d j i)=d i
  by_cases r : j=1
  · subst j
    rw [e]
    by_cases v : i=1 <;> simp [blank,compressed,v]
  rw [e,show blank d 1 j=d j by simp [blank,r],show compressed d j j=d 1/j by simp [compressed,r],
    Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ h,Nat.div_add_mod]
  by_cases v : i=1
  · subst i;simp [r]
  by_cases z : i=j <;> simp [compressed,v,z,r]

/-- Twice the upper bound for the weight needed after storing the other
parts. This tiny table avoids nonlinear arithmetic over a bounded index. -/
theorem savedTable : ∀ i : Fin 13, 0<i.val →
    2*i.val*(7*i.val+19)+i.val*i.val ≤ 902+i.val*(i.val*i.val) := by
  decide +kernel

theorem reserve {N t l : Nat} {d : Digits} (h : 902≤N) (w : N≤2*t+24)
    (size : N=l*l+2*wt d l) (a : 1≤l) (b : l≤12) :
    let j := best d l
    (store false (compressed d j) l).sum + (6*(l+1)+j+1) ≤ t := by
  let j := best d l
  obtain ⟨i,k,r⟩ := bestSpec d l a
  have q := wtMax d l (value d j) (fun x y z => (r x y z).1)
  have u := compressedCost d l j i k
  have c := storeCost false (compressed d j) l
  simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at c
  have v : 2*l*(7*l+19)+l*l ≤ 902+l*(l*l) :=
    savedTable ⟨l,by omega⟩ a
  have jle : j≤l := k
  have enough : 2*(7*l+19) ≤ l*l+2*(j*d j) := by
    apply Classical.byContradiction
    intro g
    have t := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge g) a
    rw [Nat.mul_add,Nat.mul_left_comm l 2 (j*d j),←Nat.mul_assoc l 2,Nat.mul_comm l 2] at t
    unfold value at q
    omega
  change (store false (compressed d j) l).sum + (6*(l+1)+j+1)≤t
  omega

#print axioms undoCompress
#print axioms reserve
end OPAC.Tail
