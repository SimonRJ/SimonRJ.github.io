import Plateau
namespace OPAC016
open Finset

theorem momentId (p L q z : ℤ) (h : 0 ≤ L) :
    12 * (∑ k ∈ window (p-1) (p-1+L), (q*k-z)^2) =
    L*((L^2-1)*q^2 + 3*(q*(2*p+L-1)-2*z)^2) := by
  let A : ZSeq := fun k => (k-p+1)*(((k-p+1)^2-1)*q^2 + 3*(q*(2*p+(k-p+1)-1)-2*z)^2)
  have e : ∀ k, 12*(q*k-z)^2 = diff A k := by
    intro k; unfold diff A; ring
  rw [mul_sum, sum_congr rfl (fun k _ => e k), telescope A (p-1) (p-1+L) (by omega)]
  unfold A
  ring

def cost (g : ZSeq) (q z : ℤ) (k : ℤ) := g k * (q*k-z)^2

theorem dense (g : ZSeq) (S : Finset ℤ) (p L q z H : ℤ) (h : 1 ≤ L)
    (inc : window (p-1) (p-1+L) ⊆ S) (nn : ∀ k, 0 ≤ g k)
    (cap : (∑ k ∈ S, g k) ≤ H*L)
    (floorG : ∀ k ∈ window (p-1) (p-1+L), 4*H ≤ 5*g k) :
    4*(∑ k ∈ S, g k)*((L^2-1)*q^2) ≤ 60*∑ k ∈ S, cost g q z k := by
  let T := window (p-1) (p-1+L)
  have sub : (∑ k ∈ T, cost g q z k) ≤ ∑ k ∈ S, cost g q z k :=
    sum_le_sum_of_subset_of_nonneg inc (fun k _ _ => mul_nonneg (nn k) (sq_nonneg _))
  have base : 4*H*(∑ k ∈ T, (q*k-z)^2) ≤ 5*∑ k ∈ T, cost g q z k := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro k hk
    unfold cost
    rw [← mul_assoc 5]
    exact mul_le_mul_of_nonneg_right (floorG _ hk) (sq_nonneg _)
  have hn : 0 ≤ H := by
    have u := (sum_nonneg (s:=S) (fun k _ => nn k)).trans cap
    exact nonneg_of_mul_nonneg_left u (by omega)
  have c := mul_le_mul_of_nonneg_right cap
    (mul_nonneg (show 0 ≤ L^2-1 by nlinarith) (sq_nonneg q))
  have b := mul_le_mul_of_nonneg_left (show L*((L^2-1)*q^2) ≤
      12 * (∑ k ∈ T, (q*k-z)^2) by
    rw [momentId _ _ _ _ (by omega)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by omega)) hn
  linarith only [base,sub,c,b]

/-- The high-mass case. T is the block of L integers nearest the centre.
All comparisons with the threshold t are made in squared distance units. -/
theorem broad (g : ZSeq) (S : Finset ℤ) (p L q z H t : ℤ) (h : 1 ≤ L)
    (inc : window (p-1) (p-1+L) ⊆ S) (nn : ∀ k, 0 ≤ g k)
    (upper : ∀ k, g k ≤ H)
    (mass : H*L ≤ ∑ k ∈ S, g k)
    (inside : ∀ k ∈ window (p-1) (p-1+L), (q*k-z)^2 ≤ t)
    (outside : ∀ k ∉ window (p-1) (p-1+L), t ≤ (q*k-z)^2)
    (large : (L^2-1)*q^2 ≤ 12*t) :
    (∑ k ∈ S, g k)*((L^2-1)*q^2) ≤ 12*∑ k ∈ S, cost g q z k := by
  let T := window (p-1) (p-1+L)
  have step : (∑ k ∈ T, H*((q*k-z)^2-t)) ≤ ∑ k ∈ S, (cost g q z k-g k*t) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:= fun k => cost g q z k-g k*t) inc ?_)
    · apply sum_le_sum
      intro k hk
      unfold cost
      rw [← mul_sub]
      exact mul_le_mul_of_nonpos_right (upper k) (sub_nonpos.mpr (inside _ hk))
    · intro k _ hk
      unfold cost
      dsimp only
      rw [← mul_sub]
      exact mul_nonneg (nn k) (sub_nonneg.mpr (outside _ hk))
  have card : (T.card:ℤ)=L := by
    have a := momentId p L 0 1 (by omega)
    change 12 * (∑ k ∈ T, ((0:ℤ)*k-1)^2) = _ at a
    simp at a
    linarith
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card,
      sum_sub_distrib,← sum_mul] at step
  have b := momentId p L q z (by omega)
  have hn := (nn 0).trans (upper 0)
  have e : H*(L*((L^2-1)*q^2)) ≤ H*(12*(∑ k ∈ T, (q*k-z)^2)) := by
    rw [b]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by omega)) hn
  have v := mul_nonneg (sub_nonneg.mpr mass) (sub_nonneg.mpr large)
  linarith only [step,v,e]
#print axioms dense
#print axioms broad

theorem near (q z L : ℤ) (hq : 0 < q) (hl : 1 ≤ L) :
    ∃ p : ℤ, (∀ k ∈ window (p-1) (p-1+L), (2*q*k-z)^2 ≤ (q*L)^2) ∧
      ∀ k ∉ window (p-1) (p-1+L), (q*L)^2 ≤ (2*q*k-z)^2 := by
  let b := (z-q*L)/(2*q)
  have a : 2*q*b ≤ z-q*L := by
    unfold b
    have := Int.emod_nonneg (z-q*L) (show 2*q ≠ 0 by omega)
    have := Int.emod_add_ediv (z-q*L) (2*q)
    omega
  have c : z-q*L < 2*q*(b+1) := by
    have t := Int.emod_lt_of_pos (z-q*L) (show 0 < 2*q by omega)
    have w := Int.emod_add_ediv (z-q*L) (2*q)
    unfold b
    rw [mul_add,mul_one]
    omega
  have qp : 0 ≤ q*L := by positivity
  refine ⟨b+1,?_,?_⟩
  · intro k hk
    rw [mem_window] at hk
    have h1 := mul_le_mul_of_nonneg_left (show b+1 ≤ k by omega) (show 0 ≤ 2*q by omega)
    have h2 := mul_le_mul_of_nonneg_left (show k ≤ b+L by omega) (show 0 ≤ 2*q by omega)
    have y : 2*q*k-z ≤ q*L := by linarith only [a,h2]
    have x : -(q*L) ≤ 2*q*k-z := by linarith only [c,h1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr x)]
  · intro k hk
    rw [mem_window] at hk
    by_cases t : k ≤ b
    · have h := (mul_le_mul_of_nonneg_left t (show 0 ≤ 2*q by omega)).trans a
      have w : q*L ≤ -(2*q*k-z) := by omega
      nlinarith only [w,qp]
    have u := mul_le_mul_of_nonneg_left (show b+1+L ≤ k by omega) (show 0 ≤ 2*q by omega)
    have w : q*L ≤ 2*q*k-z := by linarith only [c,u]
    nlinarith only [w,qp]

theorem varianceFloor (g : ZSeq) (p L q z H : ℤ) (h : 1 ≤ L) (hq : 0 < q)
    (nn : ∀ k, 0 ≤ g k) (upper : ∀ k, g k ≤ H)
    (floorG : ∀ k, p ≤ k → k ≤ p+L-1 → 4*H ≤ 5*g k)
    (S : Finset ℤ) (full : ∀ k, k ∉ S → g k = 0) :
    4*(∑ k ∈ S, g k)*((L^2-1)*(2*q)^2) ≤ 60*∑ k ∈ S, cost g (2*q) z k := by
  obtain ⟨b,hb,ho⟩ := near q z L hq h
  let T := S ∪ window (p-1) (p-1+L) ∪ window (b-1) (b-1+L)
  have sub : S ⊆ T := by unfold T; exact subset_union_left.trans subset_union_left
  rw [sum_subset sub (fun k _ hk => full k hk),sum_subset sub
    (fun k _ hk => show cost g (2*q) z k=0 by unfold cost; rw [full k hk,zero_mul])]
  rcases le_total (∑ k ∈ T, g k) (H*L) with m|m
  · apply dense g T p L _ _ H h (subset_union_right.trans subset_union_left) nn m
    intro k hk; rw [mem_window] at hk
    exact floorG k (by omega) (by omega)
  have r : (L^2-1)*(2*q)^2 ≤ 12*(q*L)^2 := by
    nlinarith only [sq_nonneg (q*L),sq_nonneg q]
  have t := broad g T b L (2*q) z H _ h subset_union_right nn upper m hb ho r
  have w : 0 ≤ ∑ k ∈ T, cost g (2*q) z k :=
    sum_nonneg fun k _ => mul_nonneg (nn k) (sq_nonneg _)
  linarith only [t,w]
#print axioms varianceFloor

theorem preserveNarrow (f g : ZSeq) (d : ℤ) (hf : Edge f d)
    (turn : Turn (diff g)) (nn : ∀ k, 0 ≤ g k)
    (l u : ℤ) (support : ∀ k, k ≤ l ∨ u-d ≤ k → g k = 0)
    (S : Finset ℤ) (full : ∀ k, k ∉ S → g k = 0)
    (q z : ℤ) (hq : 0 < q)
    (small : 60*∑ k ∈ S, cost g (2*q) z k <
       4*(∑ k ∈ S, g k)*(((d-2)^2-1)*(2*q)^2)) :
    Turn (conv (window l u) f (diff g)) := by
  intro i j ij fall
  by_contra! rise
  obtain ⟨p,hp,a,b,c⟩ := peakLocation f g d hf _ turn i j ij fall rise
  have gp : 0 < g p := by
    unfold diff at a; have := nn (p-1); omega
  have bounds : l < p ∧ p < u-d := by
    by_contra! h
    have := support p (by omega)
    omega
  have H : ∀ k, g k ≤ g p := by
    intro k
    rcases le_total k p with h|h
    · have w : 0 ≤ ∑ x ∈ window k p, diff g x :=
        sum_nonneg fun x hx => b x ((mem_window x k p).mp hx).2
      rw [telescope _ _ _ h] at w; omega
    have w : (∑ x ∈ window p k, diff g x) ≤ 0 :=
      sum_nonpos fun x hx => c x ((mem_window x p k).mp hx).1
    rw [telescope _ _ _ h] at w; omega
  have wd := hf.width
  have w := flat f g d hf l u p j (support l (by omega)) bounds.1 (by omega) hp b c rise
  exact (not_lt_of_ge (varianceFloor g p (d-2) q z (g p) (by omega) hq nn H
    (fun k hk ht => (w k hk (by omega)).le) S full)) small
#print axioms preserveNarrow
end OPAC016
