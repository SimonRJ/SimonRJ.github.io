import OddMix

/-!
Raw selection polynomials in x and the occupancy marker y, with finite
truncation at the degree queried. A hook basis monomial at i supplies two
raw labels at i and i+1. The even label can repeat and the odd one cannot.
-/
namespace OddSelection
open Finset Polynomial OddLayers
set_option maxHeartbeats 1500000

abbrev P := Polynomial ℤ
abbrev Q := Polynomial P

noncomputable def choice (i : ℕ) : ℕ → P
  | 0 => 1
  | t+1 => (X^(i+evenDeg i*t)) * (1+X)

noncomputable def pairGF (i n : ℕ) : Q :=
  ∑ t ∈ range (n+1), monomial t (choice i t)

noncomputable def pool (k : ℕ) (a : ℕ → ℤ) (n : ℕ) : Q :=
  ∏ i ∈ range (2*k+1), (pairGF i n)^(a i).toNat

noncomputable def raw (k : ℕ) (a : ℕ → ℤ) (s : ℕ) : P := (pool k a s).coeff s

theorem sumCoeff {R : Type} [Semiring R] (f : ℕ → Polynomial R) (n t : ℕ) :
    (∑ i ∈ range n, f i).coeff t = ∑ i ∈ range n, (f i).coeff t := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,coeff_add,ih]

theorem pairCoeff (i n t : ℕ) (h : t ≤ n) : (pairGF i n).coeff t = choice i t := by
  unfold pairGF
  rw [sumCoeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq',if_pos (mem_range.mpr (by omega))]

def Agree (s : ℕ) (p q : Q) : Prop := ∀ t ≤ s, p.coeff t = q.coeff t

theorem Agree.mul {s : ℕ} {p p' q q' : Q} (h : Agree s p p') (g : Agree s q q') :
    Agree s (p*q) (p'*q') := by
  intro t ht
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro x hx
  rw [mem_antidiagonal] at hx
  rw [h _ (by omega),g _ (by omega)]

theorem Agree.pow {s : ℕ} {p q : Q} (h : Agree s p q) (n : ℕ) :
    Agree s (p^n) (q^n) := by
  induction n with
  | zero => simp [Agree]
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem poolCoeff (k : ℕ) (a : ℕ → ℤ) (n s : ℕ) (hs : s≤n) :
    (pool k a n).coeff s = raw k a s := by
  have h : ∀ m : ℕ, Agree s (∏ i ∈ range m, (pairGF i n)^(a i).toNat)
      (∏ i ∈ range m, (pairGF i s)^(a i).toNat) := by
    intro m
    induction m with
    | zero => simp [Agree]
    | succ m ih =>
      rw [prod_range_succ,prod_range_succ]
      refine ih.mul (Agree.pow ?_ _)
      intro t ht
      rw [pairCoeff _ _ _ (by omega),pairCoeff _ _ _ ht]
  exact h (2*k+1) s le_rfl

theorem rawUnit (k : ℕ) (a : ℕ → ℤ) : raw k a 0 = 1 := by
  have h (i : ℕ) : pairGF i 0 = 1 := by simp [pairGF,choice]
  simp [raw,pool,h]

theorem rawEmpty (k s : ℕ) (hs : 0<s) : raw k (fun _ => 0) s = 0 := by
  simp [raw,pool,coeff_one,show s≠0 by omega]

theorem rawPoint (k i s : ℕ) (hi : i≤2*k) : raw k (seg i i) s = choice i s := by
  unfold raw pool
  rw [prod_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp [seg,pairCoeff]
  intro j _ ne
  have : seg i i j = 0 := by unfold seg;split <;> omega
  simp [this]

theorem rawAdd (k : ℕ) (a p : ℕ → ℤ) (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ p i)
    (s : ℕ) : raw k (fun i => a i + p i) (s+1) =
    raw k a (s+1) + raw k p (s+1) +
      ∑ z ∈ range s, raw k p (z+1) * raw k a (s-z) := by
  have e : pool k (fun i => a i + p i) (s+1) = pool k p (s+1) * pool k a (s+1) := by
    unfold pool
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [Int.toNat_add (ha i) (hp i),pow_add,mul_comm]
  change (pool k (fun i => a i + p i) (s+1)).coeff (s+1) = _
  rw [e,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (pool k p (s+1)).coeff i * (pool k a (s+1)).coeff j)]
  rw [sum_range_succ,sum_range_succ']
  simp only [Nat.sub_zero,Nat.sub_self,Nat.add_sub_add_right]
  rw [poolCoeff _ _ _ 0 (by omega),rawUnit,poolCoeff _ _ _ 0 (by omega),rawUnit,one_mul,mul_one]
  have h : (∑ z ∈ range s, (pool k p (s+1)).coeff (z+1) * (pool k a (s+1)).coeff (s-z)) =
      ∑ z ∈ range s, raw k p (z+1) * raw k a (s-z) := by
    apply sum_congr rfl
    intro z hz
    have := mem_range.mp hz
    rw [poolCoeff _ _ _ (z+1) (by omega),poolCoeff _ _ _ (s-z) (by omega)]
  rw [h]
  unfold raw
  ring

#print axioms poolCoeff
#print axioms rawPoint
#print axioms rawAdd
end OddSelection
