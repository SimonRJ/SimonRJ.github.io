import OddSelection

/-!
Hook division by 1+x via a coefficient recurrence. The addition identity
is deduced from the finite generating polynomial, without presupposing
the allocation expansion.
-/
namespace OddSelection
open Finset Polynomial OddLayers
set_option maxHeartbeats 1500000

def liftRow (w : ℕ → ℤ) : ZRow := fun j => if 0≤j then w j.toNat else 0

noncomputable def row (u : P) : ZRow := liftRow u.coeff

noncomputable def takeHook (u : P) : ℕ → ℤ
  | 0 => u.coeff 0
  | i+1 => u.coeff (i+1) - takeHook u i

noncomputable def hook (u : P) : ZRow := liftRow (takeHook u)

noncomputable def operator (k : ℕ) : HookOp := fun a s => hook (raw k a s)

theorem liftNat (w : ℕ → ℤ) (j : ℕ) : liftRow w j = w j := by simp [liftRow]
theorem liftNeg (w : ℕ → ℤ) (j : ℤ) (hj : j<0) : liftRow w j = 0 := by
  simp [liftRow,show ¬0≤j by omega]
theorem hookLow (u : P) (j : ℤ) (hj : j<0) : hook u j = 0 := liftNeg _ j hj
theorem rowLow (u : P) (j : ℤ) (hj : j<0) : row u j = 0 := liftNeg _ j hj
theorem rowNat (u : P) (i : ℕ) : row u i = u.coeff i := liftNat _ i
theorem hookNat (u : P) (i : ℕ) : hook u i = takeHook u i := liftNat _ i

theorem blockOne (v : ZRow) (j : ℤ) : block 0 1 v j = v j + v (j-1) := by
  unfold block
  simp [sum_range_succ]

theorem recover (u : P) (j : ℤ) : hook u j + hook u (j-1) = row u j := by
  by_cases h : j<0
  · rw [hookLow _ _ h,hookLow _ _ (by omega),rowLow _ _ h,zero_add]
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j=↑i := ⟨j.toNat,by omega⟩
  rw [hookNat,rowNat]
  cases i with
  | zero => rw [takeHook,hookLow _ _ (by omega),add_zero]
  | succ i =>
    rw [takeHook,Nat.cast_succ,add_sub_cancel_right,hookNat,sub_add_cancel]

theorem recoverBlock (u : P) : row u = block 0 1 (hook u) := by
  funext j
  rw [blockOne,recover]

theorem unique (u : P) (v : ZRow) (low : ∀ j, j<0 → v j=0)
    (eq : ∀ j, v j+v (j-1)=row u j) : hook u = v := by
  have nat : ∀ i : ℕ, hook u i = v i := by
    intro i
    induction i with
    | zero =>
      have h := recover u 0
      have t := eq 0
      rw [hookLow u (0-1) (by omega)] at h
      rw [low (0-1) (by omega)] at t
      simp only [Nat.cast_zero]
      omega
    | succ i ih =>
      rw [Nat.cast_succ]
      have h := recover u (i+1)
      have t := eq (i+1)
      rw [add_sub_cancel_right,ih] at h
      rw [add_sub_cancel_right] at t
      omega
  funext j
  by_cases h : j<0
  · rw [hookLow _ _ h,low _ h]
  exact (show ↑j.toNat = j by omega) ▸ nat j.toNat

theorem hookZero : hook 0 = fun _ => 0 := by
  apply unique
  · simp
  intro j
  simp [row,liftRow]

theorem hookPlus (u v : P) (j : ℤ) : hook (u+v) j = hook u j + hook v j := by
  have eq : hook (u+v) = fun j => hook u j + hook v j := by
    apply unique
    · intro j hj
      rw [hookLow _ _ hj,hookLow _ _ hj,add_zero]
    intro i
    have r : row (u+v) i = row u i+row v i := by
      simp only [row,liftRow,coeff_add]
      split <;>simp
    rw [r,←recover,←recover]
    ring
  exact congrFun eq j

theorem hookSum (u : ℕ → P) (n : ℕ) (j : ℤ) :
    hook (∑ i ∈ range n, u i) j = ∑ i ∈ range n, hook (u i) j := by
  induction n with
  | zero => simp [hookZero]
  | succ n ih => rw [sum_range_succ,sum_range_succ,hookPlus,ih]

theorem hookTimes (u : P) : hook (u*(1+X)) = row u := by
  apply unique _ _ (rowLow u)
  intro j
  by_cases h : j<0
  · rw [rowLow _ _ h,rowLow _ _ (by omega),rowLow _ _ h,zero_add]
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j=↑i := ⟨j.toNat,by omega⟩
  rw [rowNat,rowNat,mul_add,mul_one,coeff_add]
  cases i with
  | zero =>
    rw [rowLow _ _ (by omega)]
    simp
  | succ i =>
    rw [Nat.cast_succ,add_sub_cancel_right,rowNat,coeff_mul_X]

theorem productRow (u v : P) (c : ℕ) (high : ∀ x : ℕ, c<x → row u x=0)
    (j : ℤ) : row (u*v) j = mix c (row u) (row v) j := by
  by_cases h : j<0
  · rw [rowLow _ _ h]
    symm
    apply sum_eq_zero
    intro x _
    rw [rowLow v _ (by omega),mul_zero]
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j=↑i := ⟨j.toNat,by omega⟩
  let f (x : ℕ) := row u x * row v (↑i-x)
  have a : row (u*v) i = ∑ x ∈ range (i+1), f x := by
    rw [rowNat,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => u.coeff x * v.coeff y)]
    apply sum_congr rfl
    intro x hx
    have hxi := mem_range.mp hx
    unfold f
    rw [rowNat,←Nat.cast_sub (by omega : x≤i),rowNat]
  rw [a]
  change _ = ∑ x ∈ range (c+1), f x
  rcases le_total i c with t|t
  · apply sum_subset (range_mono (Nat.succ_le_succ t))
    intro x _ hx
    simp only [mem_range] at hx
    unfold f
    rw [rowLow v _ (by omega),mul_zero]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ t))
  intro x _ hx
  simp only [mem_range] at hx
  unfold f
  rw [high _ (by omega),zero_mul]

theorem hookProduct (u v : P) (c : ℕ) (high : ∀ x : ℕ, c<x → row u x=0) :
    hook (u*v) = mix c (row u) (hook v) := by
  apply unique
  · intro j hj
    apply sum_eq_zero
    intro x _
    rw [hookLow _ _ (by omega),mul_zero]
  intro j
  rw [productRow u v c high]
  unfold mix
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [show j-1-x=j-x-1 by omega,←mul_add,recover]

#print axioms recover
#print axioms hookTimes
#print axioms productRow
#print axioms hookProduct
end OddSelection

namespace OddSelection
open Finset Polynomial OddLayers
set_option maxHeartbeats 1500000

theorem rowMono (m : ℕ) : row (X^m) = fun j => if j=(m:ℤ) then 1 else 0 := by
  funext j
  simp only [row,liftRow,coeff_X_pow]
  split_ifs <;> first | rfl | omega

theorem monoShape (m : ℕ) : Centered (2*(m:ℤ)) (row (X^m)) := by
  rw [rowMono]
  constructor
  · intro j;split <;> omega
  · intro j;split_ifs <;> omega
  · intro j hj;split_ifs <;> omega

theorem pointShape (k i t : ℕ) (hi : i ≤ 2*k) (ht : 0 < t) :
    Centered (2*(evenDeg i:ℤ)*t+(2*(i:ℤ)+1-2*(evenDeg i:ℤ))-1)
      (operator k (seg i i) t) := by
  cases t with
  | zero => omega
  | succ n =>
    unfold operator
    rw [rawPoint k i _ hi,choice,hookTimes]
    have e : 2*(evenDeg i:ℤ)*(n+1)+(2*(i:ℤ)+1-2*(evenDeg i:ℤ))-1 =
        2*(↑(i+evenDeg i*n):ℤ) := by push_cast;ring
    rw [Nat.cast_succ,e]
    apply monoShape

/-- The one-layer statement still to be supplied by the degree-two raising
operator. It concerns only one interval of even cardinality at a time. -/
def IntervalShape (k : ℕ) : Prop :=
  ∀ i j, Allowed k i j → ∀ t : ℕ, 0<t →
    Centered (((i:ℤ)+j+1)*t-1) (operator k (seg i j) t)

theorem shapeOfLayer {k b : ℕ} {p : ℕ → ℤ} {c : ℕ → ℤ}
    (hk : 1≤k) (shape : IntervalShape k) (layer : Layer k p c b)
    (t : ℕ) (ht : 0<t) : Centered (c t-1) (operator k p t) := by
  cases layer with
  | interval ok => exact shape _ _ ok t ht
  | @point i ok =>
    apply pointShape k i t _ ht
    unfold evenDeg at ok
    split at ok <;> omega

theorem tailOfLayer {k b : ℕ} {p : ℕ → ℤ} {c : ℕ → ℤ}
    (hk : 1≤k) (shape : IntervalShape k) (layer : Layer k p c b)
    (t : ℕ) (ht : 0<t) : ∀ x : ℕ, (c t).toNat < x → row (raw k p t) x = 0 := by
  have h := (shapeOfLayer hk shape layer t ht).blockCentered 0 1
  unfold operator at h
  rw [←recoverBlock, show c t-1+2*0+↑(1:ℕ)=c t by omega] at h
  intro x hx
  rw [← h.sym]
  exact rowLow _ _ (by omega)

theorem bagNonneg {k : ℕ} {a : ℕ → ℤ} (bag : Bag k a) : ∀ i, 0 ≤ a i := by
  induction bag with
  | empty => simp
  | @put v i j old ok ih =>
    intro t
    apply add_nonneg (ih t)
    unfold seg
    split <;> omega

theorem layerNonneg {k b : ℕ} {p : ℕ → ℤ} {c : ℕ → ℤ}
    (layer : Layer k p c b) : ∀ i, 0 ≤ p i := by
  cases layer <;> intro t <;> unfold seg <;> split <;> omega

theorem rules (k : ℕ) (hk : 1≤k) (shape : IntervalShape k) :
    HookRules k (operator k) := by
  constructor
  · intro s hs
    unfold operator
    rw [rawEmpty k s hs,hookZero]
  · intro p c b layer t ht
    exact ⟨shapeOfLayer hk shape layer t ht,hookLow _⟩
  · intro p c b layer a bag s
    funext j
    unfold operator
    rw [rawAdd k a p (bagNonneg bag) (layerNonneg layer),hookPlus,hookPlus,hookSum]
    congr 1
    apply sum_congr rfl
    intro z _
    rw [hookProduct _ _ _ (tailOfLayer hk shape layer (z+1) (by omega)),recoverBlock]

theorem oddTurn {r k : ℕ} {D : Finset ℕ} {sign : ℕ → ℤ}
    (data : OddEstimate.Data r D sign) (hr : r=2*k+1) (hk : 8≤k)
    (a : ℕ → ℤ) (start : a 0 = 0) (outside : ∀ j, 2*k < j → a j = 0)
    (rawId : ∀ j < r, (r:ℤ)*(a (j+1)+a j) = OddEstimate.signed r D sign (j+1))
    (s : ℕ) (hs : 0<s) (shape : IntervalShape k)
    (central : ∀ i : ℕ, r*s ≤ 2*i+s → 2*i ≤ r*s+s →
      operator k a s (↑(i-1 : ℕ))*operator k a s (↑(i+1 : ℕ)) <
      operator k a s i*operator k a s i) :
    Band.Unimodal (fun i => operator k a s i) :=
  (rules k (by omega) shape).oddTurn data hr hk a start outside rawId s hs central

#print axioms pointShape
#print axioms rules
#print axioms oddTurn
end OddSelection
