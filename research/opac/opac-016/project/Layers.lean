import Mathlib.Data.Nat.Choose.Vandermonde

/-!
Reconstruction for an odd length 2*k+1.
Rows use the original hook degrees and have zero coefficients past 2*k.
-/
namespace OddLayers
open Finset

def seg (a b j : ℕ) : ℤ := if a ≤ j ∧ j ≤ b then 1 else 0

def pair (k i j : ℕ) : ℤ := seg i (2*k-i-1) j + seg (i+1) (2*k-i) j

def pairedRow (k : ℕ) (e : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range k, e i * pair k i j

theorem leftPair (k i j : ℕ) (hi : i < k) (hj : j ≤ k) :
    pair k i j = (if i < j then 2 else 0) + (if i = j then 1 else 0) := by
  unfold pair seg
  split_ifs <;> omega

theorem leftRow (k j : ℕ) (e : ℕ → ℤ) (hj : j ≤ k) :
    pairedRow k e j = 2*(∑ i ∈ range j, e i) + (if j < k then e j else 0) := by
  have h : pairedRow k e j = ∑ i ∈ range k,
      (2*(if i < j then e i else 0) + (if i = j then e i else 0)) := by
    apply sum_congr rfl
    intro i hi
    rw [leftPair k i j (mem_range.mp hi) hj]
    split_ifs <;> simp [mul_comm]; omega
  have u : ∑ i ∈ range k, (if i < j then e i else 0) = ∑ i ∈ range j, e i := by
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [h,sum_add_distrib,← mul_sum,u]
  simp

theorem recurrence (k : ℕ) (a e : ℕ → ℤ)
    (start : a 0 = 0) (base : e 0 = 0)
    (rec : ∀ i, i < k → a (i+1)-a i = e i + e (i+1))
    (j : ℕ) (hj : j ≤ k) :
    a j = 2*(∑ i ∈ range j, e i)+e j := by
  induction j with
  | zero => simp [start,base]
  | succ j ih =>
    rw [sum_range_succ]
    have := ih (by omega)
    have := rec j hj
    omega

theorem mirrorPair (k i j : ℕ) (hi : i < k) (hj : j ≤ 2*k) :
    pair k i (2*k-j) = pair k i j := by
  unfold pair seg
  split_ifs <;> omega

theorem mirrorRow (k j : ℕ) (e : ℕ → ℤ) (hj : j ≤ 2*k) :
    pairedRow k e (2*k-j) = pairedRow k e j := by
  apply sum_congr rfl
  intro i hi
  rw [mirrorPair k i j (mem_range.mp hi) hj]

theorem endRow (k j : ℕ) (e : ℕ → ℤ) (hj : 2*k < j) :
    pairedRow k e j = 0 := by
  apply sum_eq_zero
  intro i _
  have eq : pair k i j = 0 := by unfold pair seg; split_ifs <;> omega
  simp [eq]

/-- Complete signed identity for all indices, including both endpoints. -/
theorem reconstruct (k : ℕ) (a e : ℕ → ℤ)
    (start : a 0 = 0) (base : e 0 = 0)
    (rec : ∀ i, i < k → a (i+1)-a i = e i + e (i+1))
    (sym : ∀ j, j ≤ 2*k → a (2*k-j) = a j)
    (outside : ∀ j, 2*k < j → a j = 0) (j : ℕ) :
    a j = pairedRow k e j + e k * seg k k j := by
  have first : ∀ t, t ≤ k → a t = pairedRow k e t + e k * seg k k t := by
    intro t ht
    rw [recurrence k a e start base rec t ht, leftRow k t e ht]
    by_cases b : t = k
    · subst t
      simp [seg]
    simp [seg,show t < k by omega,show ¬ k ≤ t by omega]
  by_cases h : j ≤ k
  · exact first j h
  have off : seg k k j = 0 := by unfold seg; split <;> omega
  by_cases hh : j ≤ 2*k
  · have back : seg k k (2*k-j) = 0 := by unfold seg; split <;> omega
    have he := first (2*k-j) (by omega)
    rwa [sym j hh,mirrorRow k j e hh,back,← off] at he
  simp [outside j (by omega),endRow k j e (by omega),off]

/-- Removing one pair leaves the triple, resolved according to parity. -/
def extra (k j : ℕ) : ℤ :=
  if k % 2 = 0 then seg k (k+1) j else seg (k-1) k j

def tip (k : ℕ) : ℕ := if k % 2 = 0 then k-1 else k+1

def evenDeg (i : ℕ) : ℕ := if i % 2 = 0 then i else i+1

theorem lastPair (k j : ℕ) (hk : 1 ≤ k) :
    pair k (k-1) j - seg k k j = extra k j + seg (tip k) (tip k) j := by
  unfold pair extra tip seg
  split_ifs <;> omega

theorem tipCenter (k : ℕ) (hk : 1 ≤ k) :
    evenDeg (tip k) = k ∨ evenDeg (tip k) = k+1 := by
  unfold evenDeg tip
  split_ifs <;> omega

def dropOne (k : ℕ) (e : ℕ → ℤ) (i : ℕ) := e i - if i = k-1 then 1 else 0

theorem dropOneRow (k j : ℕ) (e : ℕ → ℤ) (hk : 1 ≤ k) :
    pairedRow k (dropOne k e) j = pairedRow k e j - pair k (k-1) j := by
  unfold pairedRow dropOne
  simp_rw [sub_mul,ite_mul,one_mul,zero_mul]
  rw [sum_sub_distrib]
  simp [show k-1 < k by omega]

/-- Every allowed interval has even cardinality and integral raw centre k or k+1. -/
def Allowed (k a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ 2*k ∧ (b+1-a)%2 = 0 ∧ (a+b+1=2*k ∨ a+b+1=2*(k+1))

/-- A row made by adding finitely many allowed intervals. -/
inductive Bag (k : ℕ) : (ℕ → ℤ) → Prop
  | empty : Bag k (fun _ => 0)
  | put {v : ℕ → ℤ} {a b : ℕ} : Bag k v → Allowed k a b →
      Bag k (fun j => v j + seg a b j)

theorem repeated {k a b : ℕ} {v : ℕ → ℤ} (h : Bag k v) (ok : Allowed k a b)
    (m : ℕ) : Bag k (fun j => v j + (m:ℤ)*seg a b j) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hh := Bag.put ih ok
    simpa only [Nat.cast_succ,add_mul,one_mul,add_assoc] using hh

theorem bagPair {k i : ℕ} {v : ℕ → ℤ} (h : Bag k v) (hi : i < k)
    (m : ℤ) (hm : 0 ≤ m) : Bag k (fun j => v j + m * pair k i j) := by
  have l : Allowed k i (2*k-i-1) := by unfold Allowed; omega
  have r : Allowed k (i+1) (2*k-i) := by unfold Allowed; omega
  have hh := repeated (repeated h l m.toNat) r m.toNat
  simpa only [Int.toNat_of_nonneg hm,pair,mul_add,add_assoc] using hh

theorem bagSum (k : ℕ) (e : ℕ → ℤ) (nonneg : ∀ i, i < k → 0 ≤ e i) :
    Bag k (pairedRow k e) := by
  have claim : ∀ m ≤ k, Bag k (fun j => ∑ i ∈ range m, e i * pair k i j) := by
    intro m le
    induction m with
    | zero => simpa using Bag.empty (k := k)
    | succ m ih =>
      have hh := bagPair (ih (by omega)) le (e m) (nonneg m le)
      simpa only [sum_range_succ] using hh
  exact claim k le_rfl

theorem extraBag (k : ℕ) (v : ℕ → ℤ) (h : Bag k v) (hk : 1 ≤ k) :
    Bag k (fun j => v j + extra k j) := by
  by_cases h0 : k%2 = 0
  · simpa only [extra,if_pos h0] using
      (Bag.put h (show Allowed k k (k+1) by unfold Allowed; omega))
  · simpa only [extra,if_neg h0] using
      (Bag.put h (show Allowed k (k-1) k by unfold Allowed; omega))

/-- Positive reconstruction, with either no singleton or exactly one. -/
theorem decomposition (k : ℕ) (hk : 2 ≤ k) (a e : ℕ → ℤ)
    (start : a 0 = 0) (base : e 0 = 0)
    (rec : ∀ i, i < k → a (i+1)-a i = e i + e (i+1))
    (sym : ∀ j, j ≤ 2*k → a (2*k-j) = a j)
    (outside : ∀ j, 2*k < j → a j = 0)
    (positive : ∀ i, 0 < i → i < k → 1 ≤ e i)
    (residual : -1 ≤ e k ∧ e k ≤ 1) :
    Bag k a ∨ ∃ (v : ℕ → ℤ) (l : ℕ), Bag k v ∧
      (evenDeg l = k ∨ evenDeg l = k+1) ∧ a = fun j => v j + seg l l j := by
  have id := reconstruct k a e start base rec sym outside
  have he : ∀ i, i < k → 0 ≤ e i := by
    intro i hi
    by_cases b : i = 0
    · simp [b,base]
    exact le_trans (by decide : (0:ℤ) ≤ 1) (positive i (by omega) hi)
  have cases3 : e k = 0 ∨ e k = 1 ∨ e k = -1 := by omega
  rcases cases3 with zero|one|neg
  · left
    have eq : a = pairedRow k e := by
      funext j
      simpa [zero] using id j
    rw [eq]
    exact bagSum k e he
  · right
    refine ⟨pairedRow k e, k, bagSum k e he, ?_, ?_⟩
    · unfold evenDeg; split <;> omega
    · funext j
      simpa [one] using id j
  · right
    have hp : ∀ i, i < k → 0 ≤ dropOne k e i := by
      intro i hi
      unfold dropOne
      have h := he i hi
      split
      · have := positive i (by omega) hi
        omega
      · omega
    refine ⟨_, tip k, extraBag k _ (bagSum k _ hp) (by omega), tipCenter k (by omega), ?_⟩
    funext j
    rw [dropOneRow k j e (by omega), id j, neg,neg_one_mul]
    have := lastPair k j (by omega)
    omega


def alt (k : ℕ) (v : ℕ → ℤ) : ℤ := ∑ j ∈ range (2*k+1), (-1:ℤ)^j * v j

theorem altPrefix (m : ℕ) : 2*(∑ j ∈ range m, (-1:ℤ)^j) = 1-(-1:ℤ)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ,mul_neg_one]
    omega

theorem before (n m : ℕ) (hle : m ≤ n) :
    (∑ j ∈ range n, (-1:ℤ)^j * (if j < m then 1 else 0)) =
    ∑ j ∈ range m, (-1:ℤ)^j := by
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

theorem segmentCancellation (k a b : ℕ) (ok : Allowed k a b) :
    alt k (seg a b) = 0 := by
  unfold Allowed at ok
  have row : seg a b = fun j => (if j < b+1 then (1:ℤ) else 0) -
      (if j < a then 1 else 0) := by
    funext j
    unfold seg
    split_ifs <;> omega
  unfold alt
  rw [row]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,before _ _ (by omega),before _ _ (by omega)]
  have eq : (-1:ℤ)^(b+1) = (-1:ℤ)^a := by
    let d := (b+1-a)/2
    have ee : b+1 = a+2*d := by unfold d; omega
    rw [ee,pow_add,pow_mul]
    simp
  have e := altPrefix (b+1)
  rw [eq] at e
  have f := altPrefix a
  omega

theorem pairCancellation (k i : ℕ) (hi : i < k) :
    alt k (pair k i) = 0 := by
  have l := segmentCancellation k i (2*k-i-1) (by unfold Allowed; omega)
  have r := segmentCancellation k (i+1) (2*k-i) (by unfold Allowed; omega)
  unfold alt at *
  simp_rw [pair,mul_add]
  rw [sum_add_distrib,l,r,zero_add]

theorem allCancel (k : ℕ) (e : ℕ → ℤ) : alt k (pairedRow k e) = 0 := by
  unfold alt pairedRow
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have h := pairCancellation k i (mem_range.mp hi)
  unfold alt at h
  simp_rw [mul_left_comm ((-1:ℤ)^_) (e i)]
  rw [← Finset.mul_sum,h,mul_zero]

theorem residualValue (k : ℕ) (a e : ℕ → ℤ)
    (start : a 0 = 0) (base : e 0 = 0)
    (rec : ∀ i, i < k → a (i+1)-a i = e i + e (i+1))
    (sym : ∀ j, j ≤ 2*k → a (2*k-j) = a j)
    (outside : ∀ j, 2*k < j → a j = 0) :
    alt k a = (-1:ℤ)^k * e k := by
  have eq := reconstruct k a e start base rec sym outside
  have h := allCancel k e
  have single : ∀ j, seg k k j = if j = k then 1 else 0 := by
    intro j
    unfold seg
    split_ifs <;> omega
  unfold alt at *
  simp_rw [eq,mul_add,single,mul_ite,mul_one,mul_zero]
  rw [sum_add_distrib,h,zero_add]
  simp [show k < 2*k+1 by omega]

theorem signUnit (k : ℕ) : (-1:ℤ)^k = 1 ∨ (-1:ℤ)^k = -1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_neg_one]; omega

theorem fromAlternating (k : ℕ) (hk : 2 ≤ k) (a e : ℕ → ℤ)
    (start : a 0 = 0) (base : e 0 = 0)
    (rec : ∀ i, i < k → a (i+1)-a i = e i + e (i+1))
    (sym : ∀ j, j ≤ 2*k → a (2*k-j) = a j)
    (outside : ∀ j, 2*k < j → a j = 0)
    (positive : ∀ i, 0 < i → i < k → 1 ≤ e i)
    (altBound : -1 ≤ alt k a ∧ alt k a ≤ 1) :
    Bag k a ∨ ∃ (v : ℕ → ℤ) (l : ℕ), Bag k v ∧
      (evenDeg l = k ∨ evenDeg l = k+1) ∧ a = fun j => v j + seg l l j := by
  apply decomposition k hk a e start base rec sym outside positive
  rw [residualValue k a e start base rec sym outside] at altBound
  rcases signUnit k with h|h
  · rwa [h,one_mul] at altBound
  rw [h,neg_one_mul] at altBound
  omega


/-- The recurrence for e, independent of any choice of a layer witness. -/
def weights (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => a (i+1) - a i - weights a i

/-- The coefficient sum evaluating the derivative at -1, through degree d. -/
def derivAtMinusOne (d : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range d, ((j:ℤ)+1) * (-1:ℤ)^j * f (j+1)

theorem telescoping (a f : ℕ → ℤ) (d : ℕ)
    (raw : ∀ i, i < d → f (i+1) = a (i+1) + a i) :
    derivAtMinusOne d f =
      (∑ j ∈ range d, (-1:ℤ)^j * a j) - (d:ℤ)*(-1:ℤ)^d * a d := by
  induction d with
  | zero => simp [derivAtMinusOne]
  | succ d ih =>
    have h := ih (fun i hi => raw i (by omega))
    unfold derivAtMinusOne at h ⊢
    rw [sum_range_succ,sum_range_succ,h,raw d (by omega),Nat.cast_succ,pow_succ]
    ring

theorem fromDerivative (k : ℕ) (hk : 2 ≤ k) (a f : ℕ → ℤ)
    (start : a 0 = 0)
    (sym : ∀ j, j ≤ 2*k → a (2*k-j) = a j)
    (outside : ∀ j, 2*k < j → a j = 0)
    (raw : ∀ j, j ≤ 2*k → f (j+1) = a (j+1) + a j)
    (positive : ∀ i, 0 < i → i < k → 1 ≤ weights a i)
    (slope : -1 ≤ derivAtMinusOne (2*k+1) f ∧ derivAtMinusOne (2*k+1) f ≤ 1) :
    Bag k a ∨ ∃ (v : ℕ → ℤ) (l : ℕ), Bag k v ∧
      (evenDeg l = k ∨ evenDeg l = k+1) ∧ a = fun j => v j + seg l l j := by
  apply fromAlternating k hk a (weights a) start rfl _ sym outside positive
  · unfold alt
    rw [telescoping a f (2*k+1) (fun j hj => raw j (by omega)), outside (2*k+1) (by omega),mul_zero,sub_zero] at slope
    exact slope
  · intro i _
    rw [weights]
    omega

#print axioms reconstruct
#print axioms decomposition
#print axioms residualValue
#print axioms fromAlternating
#print axioms telescoping
#print axioms fromDerivative
end OddLayers
