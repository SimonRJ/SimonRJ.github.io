import Packing
namespace Strip
def rest : Nat → D → D
| 0,d => d
| k+1,d => rest k (tail4 d)
theorem sizeRest (k : Nat) (d : D) : (rest k d).length=d.length-4*k := by
  induction k generalizing d with
  | zero => simp [rest]
  | succ k ih => rw [rest,ih];simp only [tail4,List.length_tail];omega
theorem sizePack (m B k i : Nat) (d : D) :
    (pack m B k d i).length=3*k+(d.length-4*k) := by
  induction k generalizing d i with
  | zero => simp [pack]
  | succ k ih =>
    simp only [pack,List.length_cons,ih,tail4,List.length_tail];omega
theorem packed {m B k i : Nat} {d : D} (v : shape d) : shape (pack m B k d i) := by
  induction k generalizing d i with
  | zero => exact v
  | succ k ih =>
    rw [pack]
    exact ⟨okPair _ _,okPair _ _,okPair _ _,ih (tailsS v)⟩
theorem wtTail (i : Nat) (d : D) :
    wt i d=i*qty (atD d)+wt (i+1) d.tail := by
  cases d with
  | nil => simp [atD,zeroD,qty,wt]
  | cons => rfl
theorem reduce (i j : Nat) (a : j≤2*i) (d : D) : 2*(j*small d)≤i*qty (atD d) := by
  have w := Nat.mul_le_mul_right (small d) a
  have e := Nat.mul_le_mul_left i (show 4*small d ≤ qty (atD d) by unfold small;omega)
  rw [Nat.mul_comm 4,←Nat.mul_assoc] at e
  rw [Nat.mul_assoc] at w
  omega
def front (i : Nat) (d : D) := i*qty (atD d)+(i+1)*qty (atD d.tail)+
  (i+2)*qty (atD d.tail.tail)+(i+3)*qty (atD d.tail.tail.tail)
theorem blockBound {i j : Nat} (hi : 1≤i) (hj : j≤i) (d : D) :
    2*((j+1)*(small d+small d.tail)+(j+2)*(small d.tail.tail+small d.tail.tail.tail))≤front i d := by
  have a := reduce i (j+1) (by omega) d
  have b := reduce (i+1) (j+1) (by omega) d.tail
  have c := reduce (i+2) (j+2) (by omega) d.tail.tail
  have e := reduce (i+3) (j+2) (by omega) d.tail.tail.tail
  unfold front;rw [Nat.mul_add (j+1),Nat.mul_add (j+2)];omega
theorem splitWt (i : Nat) (d : D) : wt i d=front i d+wt (i+4) (tail4 d) := by
  rw [wtTail i,wtTail (i+1),wtTail (i+2),wtTail (i+3)]
  unfold front tail4;rw [show i+3+1=i+4 by omega];omega
theorem save {m B : Nat} (p : 0<B) (k i j bound q : Nat) (d : D)
    (hi : 1≤i) (hj : j≤i) (hb : j+3*k≤bound) (v : narrow m (4*k) d) :
    2*wt j (pack m B k d q) ≤ wt i d + wt (j+3*k) (rest k d) + 2*(k*(bound*cap4 m B)) := by
  induction k generalizing i j q d with
  | zero =>
    simp only [pack,rest,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    have e := shiftWt j (i-j) d
    rw [show j+(i-j)=i by omega] at e;omega
  | succ k ih =>
    rw [Nat.mul_succ] at v
    have a := ih (i+4) (j+3) (q/B) (tail4 d) (by omega) (by omega) (by omega) (tailsN v)
    have b := blockBound hi hj d
    have c := Nat.mul_le_mul (show j≤bound by omega) (Nat.le_of_lt (sigLt v (Nat.mod_lt q p)))
    rw [pack,wt,wt,wt,pairQty,pairQty,pairQty,Nat.add_zero,splitWt i,rest,
      show j+3*(k+1)=j+3+3*k by omega,Nat.succ_mul k]
    rw [show j+1+1+1=j+3 by omega,show j+1+1=j+2 by omega]
    omega
theorem tailWt (i k : Nat) (d : D) : wt (i+4*k) (rest k d) ≤ wt i d := by
  induction k generalizing i d with
  | zero => simp [rest]
  | succ k ih =>
    rw [rest,show i+4*(k+1)=i+4+4*k by omega,splitWt i]
    exact Nat.le_add_left_of_le (ih _ _)
theorem square (d k : Nat) :
    (3*k+(d-4*k))*(3*k+(d-4*k))+k*d≤d*d+13*(k*k) := by
  by_cases a : 4*k≤d
  · generalize e : d-4*k=r
    rw [show d=4*k+r by omega];grind
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.add_zero]
    have e := Nat.mul_le_mul_left k (show d≤4*k by omega)
    grind
def scale (m B : Nat) := 30+8*cap4 m B
theorem fitsBudget {m B k : Nat} {d : D} (p : 0<B) (hk : 0<k) (v : narrow m (4*k) d)
    (big : 4*(scale m B*k)*(scale m B*k)≤cost d) (q : Nat) :
    cost (pack m B k d q)≤cost d := by
  apply Classical.byContradiction; intro bad
  have s := save p k 1 1 (4*k) q d (by decide) (by decide) (by omega) v
  have sq := square d.length k
  have w := tailWt 1 k d
  rw [show 1+4*k=1+3*k+k by omega,shiftWt] at w
  unfold cost at bad big
  rw [sizePack] at bad
  let L := scale m B*k
  have eq : L*k=30*(k*k)+2*(k*(4*k*cap4 m B)) := by unfold L scale;grind
  have le : k≤L := by
    unfold L;exact Nat.le_mul_of_pos_left _ (by unfold scale;omega)
  have a : d.length ≤ L := Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm d.length];omega : d.length*k≤L*k) hk
  have b : mass (rest k d) ≤ L := Nat.le_of_mul_le_mul_right
    (by rw [Nat.mul_comm (mass _)];omega : mass (rest k d)*k≤L*k) hk
  have c : 1+3*k+(rest k d).length ≤ L := by
    rw [sizeRest]
    by_cases h : 4*k≤d.length
    · omega
    · have u : 4*k≤L := Nat.mul_le_mul_right _ (by unfold scale;omega)
      omega
  have e := Nat.le_trans (boundWt (rest k d) (1+3*k)) (Nat.mul_le_mul c b)
  have f := Nat.mul_le_mul a a
  have g := Nat.mul_le_mul_left L le
  change 4*L*L≤_ at big
  rw [Nat.mul_assoc] at big
  have : 0<L*L := Nat.mul_pos (by omega) (by omega)
  omega
#print axioms fitsBudget
