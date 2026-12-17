import Transfer
namespace Transfer
open Finset OPAC016 CauchyProduct
set_option maxHeartbeats 1400000

/-- A selection is a vector of multiplicities on labels of given costs. -/
abbrev Selection (m : ℕ) := Fin m → ℕ

variable {m : ℕ}
def valid (cost : Fin m → ℕ) (M : ℕ) (n : ℤ) (x : Selection m) : Prop :=
  (∑ k, x k) = M ∧ (∑ k, (cost k:ℤ) * x k) = n ∧
  ∀ k, cost k % 2 = 1 → x k ≤ 1

def zeroOut (i z : Fin m) (l : ℕ) (x : Selection m) : Selection m :=
  fun k => (x k - if k = i then l else 0) + if k = z then l else 0

theorem zeroOut_inj {i z : Fin m} {l : ℕ} {x y : Selection m} (hx : l ≤ x i)
    (hy : l ≤ y i) (eq : zeroOut i z l x = zeroOut i z l y) : x = y := by
  funext k
  have a := congrFun eq k
  unfold zeroOut at a
  by_cases b : k = i
  · subst k; simp at a; omega
  simp [b] at a; exact a

theorem valid_zeroOut {cost : Fin m → ℕ} {M : ℕ} {n : ℤ} {x : Selection m}
    {i z : Fin m} {l : ℕ} (hz : cost z = 0) (hx : valid cost M n x) (hl : l ≤ x i) :
    valid cost M (n - l*(cost i:ℤ)) (zeroOut i z l x) := by
  have eq (k : Fin m) : zeroOut i z l x k + (if k=i then l else 0) =
      x k + (if k=z then l else 0) := by
    unfold zeroOut
    by_cases b : k=i
    · subst k; simp; omega
    simp [b]
  refine ⟨?_,?_,?_⟩
  · have t := sum_congr (s₁ := univ) rfl fun k _ => eq k
    simp [sum_add_distrib,hx.1] at t; exact t
  · have w (k : Fin m) :
        (cost k:ℤ)*zeroOut i z l x k + (if k=i then (cost k:ℤ)*l else 0) =
        (cost k:ℤ)*x k + (if k=z then (cost k:ℤ)*l else 0) := by
      have e := congrArg (fun p : ℕ => (cost k:ℤ)*p) (eq k)
      simpa [mul_add,mul_ite] using e
    have t := sum_congr (s₁ := univ) rfl fun k _ => w k
    simp [sum_add_distrib,hx.2.1,hz] at t
    linarith
  intro k hk
  have nz : k ≠ z := by rintro rfl; omega
  simpa [zeroOut,nz] using (le_trans (Nat.sub_le (x k) (if k=i then l else 0)) (hx.2.2 k hk))

structure Counts (cost : Fin m → ℕ) (M : ℕ) (u : ZSeq) where
  row : ℤ → Finset (Selection m)
  mem : ∀ x n, x ∈ row n ↔ valid cost M n x
  card : ∀ n, ((row n).card:ℚ) = R u n

variable {cost : Fin m → ℕ} {M : ℕ} {u : ZSeq}

/-- Selection count at a positive threshold is bounded by the shifted row. -/
theorem Counts.threshold (c : Counts cost M u) {z i : Fin m}
    (hz : cost z = 0) (n : ℤ) (l : ℕ) :
    (∑ x ∈ c.row n, if l ≤ x i then (1:ℚ) else 0) ≤ R u (n-l*(cost i:ℤ)) := by
  rw [sum_boole,← c.card]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (zeroOut i z l)
  · intro x hx
    obtain ⟨h,k⟩ := mem_filter.mp hx
    exact (c.mem ..).mpr (valid_zeroOut hz ((c.mem ..).mp h) k)
  intro x hx y hy h
  exact zeroOut_inj (mem_filter.mp hx).2 (mem_filter.mp hy).2 h

theorem Counts.occupancy (c : Counts cost M u) {z : Fin m} (hz : cost z = 0)
    (n : ℤ) (j : ℕ) (G : Finset (Fin m)) (hG : ∀ i ∈ G, cost i = j)
    (L : ℕ) (cap : ∀ x ∈ c.row n, ∀ i ∈ G, x i ≤ L) :
    (∑ x ∈ c.row n, ∑ i ∈ G, (x i:ℚ)) ≤
      (G.card:ℚ) * ∑ l ∈ range L, R u (n-((l:ℤ)+1)*j) := by
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have e (x : Selection m) (hx : x ∈ c.row n) :
      (x i:ℚ) = ∑ l ∈ range L, if l+1 ≤ x i then (1:ℚ) else 0 := by
    rw [sum_boole]
    have w : {l ∈ range L | l+1 ≤ x i} = range (x i) := by
      ext l; simp; have := cap x hx i hi; omega
    rw [w,card_range]
  rw [sum_congr rfl e,sum_comm]
  apply sum_le_sum
  intro l _
  simpa [hG i hi] using c.threshold (i:=i) hz n (l+1)

/-- Average occupancy at a fixed multiplicity threshold. Empty groups are
allowed, so costs without a contribution may be included as padding. -/
structure Packet (cost : Fin m → ℕ) (h : ℕ) where
  group : Finset (Fin m)
  copies : ℕ
  shift : ∀ i ∈ group, copies * cost i = h

def Packet.share {h : ℕ} (p : Packet cost h) (x : Selection m) : ℚ :=
  (∑ i ∈ p.group, if p.copies ≤ x i then (1:ℚ) else 0) / p.group.card

theorem Counts.share (c : Counts cost M u) {z : Fin m} (hz : cost z = 0)
    (n : ℤ) {h : ℕ} (p : Packet cost h) :
    (∑ x ∈ c.row n, p.share x) ≤ R u (n-h) := by
  unfold Packet.share
  simp only [div_eq_mul_inv,← sum_mul]; rw [← div_eq_mul_inv,sum_comm]
  by_cases b : p.group.card = 0
  · rw [b, Nat.cast_zero,div_zero, ← c.card]
    positivity
  apply (div_le_iff₀ (show (0:ℚ) < p.group.card by exact_mod_cast Nat.pos_of_ne_zero b)).2
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have w := c.threshold (i:=i) hz n p.copies
  rw [← Nat.cast_mul,p.shift i hi] at w; exact w

def packetSum {h : ℕ} (p : ℕ → Packet cost h) (x : Selection m) : ℚ :=
  ∑ j ∈ range h, (p j).share x

theorem Counts.extra (c : Counts cost M u) {z : Fin m} (hz : cost z = 0)
    (n : ℤ) {h : ℕ} (p : ℕ → Packet cost h) :
    (∑ x ∈ c.row n, packetSum p x) ≤ (h:ℚ)*R u (n-h) := by
  unfold packetSum
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range h, R u (n-h) := sum_le_sum fun j _ => c.share hz n (p j)
    _ = _ := by simp

/-- A transfer scheme only needs pointwise bounds at individual selections.
Each term in the mass discarded is charged to a threshold at cost at least
three, and each ordinary error in the reverse move to a product l*j ≥ 4. -/
structure Flow (c : Counts cost M u) (n a : ℤ) (N : ℕ) where
  z : Fin m
  free : cost z = 0
  raiseMass : Selection m → Selection m → ℚ
  lowerMass : Selection m → Selection m → ℚ
  fail : ∀ j : ℕ, Packet cost (j+3)
  exceptional : Packet cost 2
  upExtra : ∀ j : ℕ, ℕ → Packet cost (j+4)
  downExtra : ∀ j : ℕ, ℕ → Packet cost (j+4)
  source : ∀ x ∈ c.row n, 1 ≤ (∑ y ∈ c.row (n+1), raiseMass x y) +
    (∑ y ∈ c.row (n-2), lowerMass x y) +
    2*(∑ j ∈ range N, (fail j).share x)
  up : ∀ y ∈ c.row (n+1), 10*(a:ℚ)*((∑ x ∈ c.row n, raiseMass x y) -
      9/(4*(u 1:ℚ))*exceptional.share y) ≤
    47*(1 + ∑ j ∈ range N, packetSum (upExtra j) y)
  down : ∀ y ∈ c.row (n-2), 25*(∑ x ∈ c.row n, lowerMass x y) ≤
    7*(a:ℚ)^2*(1 + ∑ j ∈ range N, packetSum (downExtra j) y)

variable {c : Counts cost M u} {n a : ℤ} {N : ℕ}

theorem Flow.discarded (f : Flow c n a N) :
    (∑ x ∈ c.row n, 2*(∑ j ∈ range N, (f.fail j).share x)) ≤ 2*lostTail u n N := by
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro j _
  have t := c.share f.free n (f.fail j)
  rw [Nat.cast_add, Nat.cast_ofNat, show n-((j:ℤ)+3)=n-3-j by omega] at t
  exact t

theorem Flow.rising (f : Flow c n a N) :
    10*(a:ℚ)*((∑ x ∈ c.row n, ∑ y ∈ c.row (n+1), f.raiseMass x y) -
    ∑ y ∈ c.row (n+1), 9/(4*(u 1:ℚ))*f.exceptional.share y) ≤
    47*(R u (n+1)+upTail u n N) := by
  rw [sum_comm,← sum_sub_distrib,mul_sum]
  apply (sum_le_sum f.up).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,c.card,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add_left
  apply sum_le_sum
  intro j _
  have t := c.extra f.free (n+1) (f.upExtra j)
  push_cast at t
  rw [show n+1-((j:ℤ)+4)=n-3-j by omega] at t
  exact t

theorem Flow.falling (f : Flow c n a N) :
    25*(∑ x ∈ c.row n, ∑ y ∈ c.row (n-2), f.lowerMass x y) ≤
    7*(a:ℚ)^2*(R u (n-2)+downTail u n N) := by
  rw [sum_comm,mul_sum]
  apply (sum_le_sum f.down).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,c.card,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  apply sum_le_sum
  intro j _
  have t := c.extra f.free (n-2) (f.downExtra j)
  push_cast at t
  rw [show n-2-((j:ℤ)+4)=n-6-j by omega] at t
  exact t

theorem Flow.toTotals (f : Flow c n a N) (b : 0 < u 1) :
    Nonempty (Totals u n a N) := by
  let exc := ∑ y ∈ c.row (n+1), 9/(4*(u 1:ℚ))*f.exceptional.share y
  let up := ∑ x ∈ c.row n, ∑ y ∈ c.row (n+1), f.raiseMass x y
  refine ⟨⟨up,_,_,exc,up-exc,?_,f.discarded,?_,f.rising,?_,f.falling⟩⟩
  · have t := sum_le_sum f.source
    rw [sum_const,nsmul_eq_mul,mul_one,c.card,sum_add_distrib,sum_add_distrib] at t
    exact t
  · rw [sub_add_cancel]
  have p : (0:ℚ) < u 1 := by exact_mod_cast b
  have e := c.share f.free (n+1) f.exceptional
  rw [Nat.cast_ofNat,show n+1-2=n-1 by omega] at e
  unfold exc
  rw [← mul_sum,← mul_assoc,mul_div_cancel₀ _ (show 4*(u 1:ℚ) ≠ 0 by positivity)]
  exact mul_le_mul_of_nonneg_left e (by norm_num)

theorem Entry.atomOfFlow {d : ℤ} (h : Entry u d) (c : Counts cost M u)
    (flows : ∀ a, 12 ≤ a → 5*a ≤ 7*u 1 → ∀ n, 4 ≤ n → n ≤ d →
      3*a^2*u (n-2) < 5*u n → ∃ N, Nonempty (Flow c n a N)) : Atom u d := by
  apply h.atom
  intro a ha ab n l r bad
  obtain ⟨k,⟨f⟩⟩ := flows a ha ab n l r bad
  exact ⟨k,f.toTotals (by omega)⟩
#print axioms valid_zeroOut
#print axioms Counts.threshold
#print axioms Counts.occupancy
#print axioms Counts.share
#print axioms Flow.toTotals
#print axioms Entry.atomOfFlow
end Transfer
