import Variance
import Plateau

/-! A variable terminal strip in the variance obstruction. -/
namespace GeneralEdge
open OPAC016 Finset
set_option maxHeartbeats 1000000

structure Edge (f : ZSeq) (d c : ℤ) : Prop where
  width : 2*c ≤ d
  strip : 0 ≤ c
  supp : Supported f d
  minors : ∀ a b i j : ℤ, a < b → i < j →
    f (i-a)*f (j-b) < f (i-b)*f (j-a) → d-c ≤ i-b
  out : ∀ t, d-c ≤ t → t ≤ d → ∀ j, 0 ≤ j → f (t+j) ≤ f t
  inward : ∀ t, d-c ≤ t → t ≤ d → ∀ j, 1 ≤ j → j ≤ d-2*c → 5*f t ≤ f (t-j)

theorem Edge.nn {f : ZSeq} {d c : ℤ} (hf : Edge f d c) (k : ℤ) : 0 ≤ f k := by
  by_cases b : 0 ≤ k ∧ k ≤ d
  · exact ((hf.supp _).1 b).le
  rw [(hf.supp _).2 (by omega)]

theorem peakLocation (f g : ZSeq) (d c : ℤ) (hf : Edge f d c)
    (S : Finset ℤ) (turn : Turn (diff g)) (i j : ℤ) (ij : i < j)
    (fall : conv S f (diff g) i < 0) (rise : 0 < conv S f (diff g) j) :
    ∃ p, (d-c ≤ j-p ∧ j-p ≤ d) ∧ 0 < diff g p ∧
      (∀ k, k ≤ p → 0 ≤ diff g k) ∧ (∀ k, p < k → diff g k ≤ 0) := by
  obtain ⟨a,b,ab,ha,hb,bad⟩ := locate S f _ hf.nn turn i j ij fall rise
  have lo := hf.minors a b i j ab ij bad
  have hi : j-a ≤ d := by
    by_contra! e
    rw [(hf.supp _).2 (Or.inr e),mul_zero] at bad
    exact (not_lt_of_ge (mul_nonneg (hf.nn _) (hf.nn _))) bad
  let T := (window (a-1) (b-1)).filter (fun k => 0 < diff g k)
  have ne : T.Nonempty := ⟨a,mem_filter.mpr ⟨(mem_window _ _ _).mpr (by omega),ha⟩⟩
  let p := T.max' ne
  have hp : p ∈ T := max'_mem _ _
  obtain ⟨e,pos⟩ := mem_filter.mp hp
  rw [mem_window] at e
  refine ⟨p,⟨by omega,by omega⟩,pos,?_,?_⟩
  · intro k hk
    by_contra! z
    have w : k ≠ p := by intro q; rw [q] at z; omega
    exact (not_lt_of_ge (turn _ _ (by omega : k<p) z)) pos
  intro k hk
  by_cases q : b ≤ k
  · rcases q.eq_or_lt with h|h
    · rw [←h]; exact hb.le
    exact turn b k h hb
  by_contra! h
  have mem : k ∈ T := mem_filter.mpr ⟨(mem_window _ _ _).mpr (by omega),h⟩
  exact (not_le_of_gt hk) (le_max' _ _ mem)

theorem flat (f g : ZSeq) (d c : ℤ) (hf : Edge f d c)
    (l u p j : ℤ) (h0 : g l=0) (lp : l<p) (uj : j ≤ u)
    (peak : d-c ≤ j-p ∧ j-p ≤ d)
    (left : ∀ k, k ≤ p → 0 ≤ diff g k) (right : ∀ k, p < k → diff g k ≤ 0)
    (rise : 0 < conv (window l u) f (diff g) j) :
    ∀ r, p ≤ r → r ≤ p+d-2*c → 4*g p < 5*g r := by
  intro r pr rd
  let w := f (j-p)
  have wd := hf.width
  have strip := hf.strip
  have wp : 0 < w := (hf.supp _).1 (by omega)
  let A : ZSeq := fun k => if k ≤ p then w*g k else w*(5*g (min k r)-4*g p)
  have cmp : ∀ k : ℤ, f (j-k)*diff g k ≤ diff A k := by
    intro k
    by_cases h : k ≤ p
    · have z : f (j-k) ≤ w := by
        rw [show j-k=j-p+(p-k) by omega]
        exact hf.out _ peak.1 peak.2 _ (by omega)
      apply le_trans (mul_le_mul_of_nonneg_right z (left k h))
      simp only [diff,A,if_pos h,if_pos (show k-1 ≤ p by omega),mul_sub,le_refl]
    have eq : ∀ a, p ≤ a → A a = w*(5*g (min a r)-4*g p) := by
      intro a ha
      unfold A
      split
      · rw [show a=p by omega,min_eq_left pr,show 5*g p-4*g p=g p by omega]
      rfl
    change _ ≤ A k - A (k-1)
    rw [eq k (by omega),eq (k-1) (by omega)]
    by_cases b : k ≤ r
    · rw [min_eq_left b,min_eq_left (show k-1 ≤ r by omega)]
      have big : 5*w ≤ f (j-k) := by
        rw [show j-k=j-p-(k-p) by omega]
        exact hf.inward _ peak.1 peak.2 _ (by omega) (by omega)
      apply le_trans (mul_le_mul_of_nonpos_right big (right k (by omega)))
      unfold diff
      exact le_of_eq (by ring)
    rw [min_eq_right (by omega : r ≤ k),min_eq_right (by omega : r ≤ k-1),sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos (hf.nn _) (right _ (by omega))
  have z : 0 < A u - A l := by
    rw [← telescope A l u (by omega)]
    exact lt_of_lt_of_le rise (sum_le_sum (fun k _ => cmp k))
  have ru : r ≤ u := by omega
  by_cases pu : p = u
  · have : r = p := by omega
    subst r
    have t : 0 < w*g p := by simpa [A,pu,h0,lp.le,show l ≤ u by omega] using z
    have := pos_of_mul_pos_right t wp.le
    omega
  simp only [A,if_neg (show ¬ u ≤ p by omega),min_eq_right ru,
    if_pos lp.le,h0,mul_zero,sub_zero] at z
  exact sub_pos.mp (pos_of_mul_pos_right z wp.le)

theorem preserveNarrow (f g : ZSeq) (d c : ℤ) (hf : Edge f d c)
    (turn : Turn (diff g)) (nn : ∀ k, 0 ≤ g k)
    (l u : ℤ) (support : ∀ k, k ≤ l ∨ u-d ≤ k → g k = 0)
    (S : Finset ℤ) (full : ∀ k, k ∉ S → g k = 0)
    (q z : ℤ) (hq : 0 < q)
    (small : 60*∑ k ∈ S, cost g (2*q) z k <
       4*(∑ k ∈ S, g k)*(((d-2*c+1)^2-1)*(2*q)^2)) :
    Turn (conv (window l u) f (diff g)) := by
  intro i j ij fall
  by_contra! rise
  obtain ⟨p,hp,a,b,r⟩ := peakLocation f g d c hf _ turn i j ij fall rise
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
      sum_nonpos fun x hx => r x ((mem_window x p k).mp hx).1
    rw [telescope _ _ _ h] at w; omega
  have wd := hf.width
  have w := flat f g d c hf l u p j (support l (by omega)) bounds.1 (by omega) hp b r rise
  exact (not_lt_of_ge (varianceFloor g p (d-2*c+1) q z (g p) (by omega) hq nn H
    (fun k hk ht => (w k hk (by omega)).le) S full)) small

#print axioms peakLocation
#print axioms flat
#print axioms preserveNarrow
end GeneralEdge
