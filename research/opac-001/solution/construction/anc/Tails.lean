import FirstLoss
namespace Strip
open OPAC
def unitCost (k : Nat) := 2*(scale 14 1*k)
theorem scaleBound {B : Nat} (b : 0<B) : scale 14 B≤scale 14 1*B := by
  simp only [scale,cap4,base];omega
theorem scaleEnough {B k n : Nat} (b : 0<B) (l : B*unitCost k≤n.sqrt) :
    4*(scale 14 B*k)*(scale 14 B*k)≤n := by
  have e := Nat.mul_le_mul_right k (scaleBound b)
  have w : 2*(scale 14 B*k) ≤ n.sqrt := by
    have t := Nat.mul_le_mul_left 2 e
    rw [show 2*(scale 14 1*B*k)=B*unitCost k by unfold unitCost;grind] at t
    omega
  rw [show 4*(scale 14 B*k)*(scale 14 B*k)=(2*(scale 14 B*k))*(2*(scale 14 B*k)) by grind]
  exact Nat.le_trans (Nat.mul_le_mul w w) (Nat.sqrt_le n)
theorem expBound {h : Int} (hp : h=2 ∨ h=3) (n : Nat) :
    freq n (fun d => ¬live h d) * 2^(n.sqrt/(2*unitCost 1)) ≤ (parts n).length := by
  let k := n.sqrt/(2*unitCost 1)
  change _ * 2^k ≤ _
  by_cases h0 : k=0
  · rw [h0,Nat.pow_zero,Nat.mul_one]
    unfold freq
    exact Nat.le_trans (List.length_filter_le _ _) (by simp [pop])
  have b : 2*unitCost k≤n.sqrt := by
    rw [show 2*unitCost k=k*(2*unitCost 1) by unfold unitCost;grind]
    exact Nat.div_mul_le_self _ _
  exact exponential hp n k (Nat.pos_of_ne_zero h0) (scaleEnough (by decide) b)
def cutAt (r : Nat) := 2*r+1
def factor (k : Nat) := 2*unitCost k
theorem rareTail (r M : Nat) : ∃ N, ∀ n≥N,
    freq n (narrow 14 (4*cutAt r)) * n^r * M ≤ (parts n).length := by
  let k := cutAt r
  let L := unitCost k
  have hp : k>0 := by unfold k cutAt;omega
  have hL : L>0 := Nat.mul_pos (by decide) (Nat.mul_pos (by unfold scale;omega) hp)
  let R := (2*L)^(2*r)*M+1
  refine ⟨(R*L)*(R*L),?_⟩
  intro n hn
  let B := n.sqrt/L
  have lb : R≤B := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    apply Classical.byContradiction;intro h
    have e := Nat.mul_le_mul (show n.sqrt+1≤R*L by omega) (show n.sqrt+1≤R*L by omega)
    exact Nat.not_le_of_lt (Nat.lt_succ_sqrt n) (Nat.le_trans e hn)
  have bp : 0<B := by unfold R at lb;omega
  have e : B*unitCost k≤n.sqrt := Nat.div_mul_le_self _ _
  have a := density (f:=narrow 14 (4*k)) bp hp (scaleEnough bp e) (fun _ _ u => u)
  have b : n.sqrt+1≤(2*L)*B := by
    have t : n.sqrt/L < 2*B := by change B<2*B;omega
    have g := (Nat.div_lt_iff_lt_mul hL).mp t
    rw [show 2*B*L=2*L*B by grind] at g;omega
  have c := Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_sqrt n)) (Nat.mul_le_mul b b)
  have d := Nat.pow_le_pow_left c r
  rw [←Nat.pow_two,←Nat.pow_mul,Nat.mul_pow] at d
  rw [Nat.mul_assoc]
  apply Nat.le_trans _ a
  apply Nat.mul_le_mul_left
  unfold k cutAt
  rw [Nat.pow_succ]
  have t := Nat.mul_le_mul_right M d
  rw [show (2*L)^(2*r)*B^(2*r)*M=B^(2*r)*((2*L)^(2*r)*M) by grind] at t
  exact Nat.le_trans t (Nat.mul_le_mul_left _ (by unfold R at lb;omega))
#print axioms rareTail
#print axioms expBound
