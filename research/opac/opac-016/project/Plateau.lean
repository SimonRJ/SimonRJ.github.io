import Eleven
namespace OPAC016
open Finset
theorem locate (S : Finset ℤ) (f g : ZSeq) (hf : ∀ i, 0 ≤ f i) (hg : Turn g) (i j : ℤ) (_hij : i < j)
    (hneg : conv S f g i < 0) (hpos : 0 < conv S f g j) :
    ∃ a b : ℤ, a < b ∧ 0 < g a ∧ g b < 0 ∧ f (i-a)*f (j-b) < f (i-b)*f (j-a) := by
  by_contra! no
  rw [splitConv] at hneg hpos
  have cross : conv S f (pos g) j * conv S f (neg g) i ≤
               conv S f (pos g) i * conv S f (neg g) j := by
    unfold conv
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro a _
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro b _
    by_cases ha : 0 < g a
    · by_cases hb : g b < 0
      · have hab : a < b := by
          rcases lt_trichotomy a b with l|q|r
          · exact l
          · subst b; omega
          · have := hg b a r hb
            omega
        have hn : 0 ≤ pos g a * neg g b := mul_nonneg (le_max_right _ _) (le_max_right _ _)
        have hh := mul_le_mul_of_nonneg_right (no a b hab ha hb) hn
        linarith only [hh]
      · have : neg g b = 0 := by unfold neg; omega
        simp [this]
    · have : pos g a = 0 := by unfold pos; omega
      simp [this]
  have a : 0 ≤ conv S f (pos g) i :=
    sum_nonneg fun k _ => mul_nonneg (hf _) (le_max_right _ _)
  have b : 0 ≤ conv S f (neg g) j :=
    sum_nonneg fun k _ => mul_nonneg (hf _) (le_max_right _ _)
  have t := mul_lt_mul_of_pos_right (show conv S f (neg g) j < conv S f (pos g) j by omega)
    (show 0 < conv S f (neg g) i by omega)
  have u := mul_le_mul_of_nonneg_left (show conv S f (pos g) i ≤ conv S f (neg g) i by omega) b
  linarith

/-- A kernel whose only possible bad comparisons touch the top four terms. -/
structure Edge (f : ZSeq) (d : ℤ) : Prop where
  width : 20 ≤ d
  supp : Supported f d
  last : f d = 1
  pen : 5 ≤ f (d-1)
  bulk : ∀ u, 1 ≤ u → u ≤ d-2 → 5*f (d-1) ≤ f u
  minors : ∀ a b i j : ℤ, a < b → i < j →
    f (i-a)*f (j-b) < f (i-b)*f (j-a) → j-a=d ∧ d-3 ≤ i-b

theorem peakLocation (f g : ZSeq) (d : ℤ) (hf : Edge f d)
    (S : Finset ℤ) (turn : Turn (diff g)) (i j : ℤ) (ij : i < j)
    (fall : conv S f (diff g) i < 0) (rise : 0 < conv S f (diff g) j) :
    ∃ p, (j-p=d ∨ j-p=d-1) ∧ 0 < diff g p ∧
      (∀ k, k ≤ p → 0 ≤ diff g k) ∧ (∀ k, p < k → diff g k ≤ 0) := by
  have nn : ∀ t, 0 ≤ f t := by
    intro t
    by_cases h : 0 ≤ t ∧ t ≤ d
    · exact ((hf.supp t).1 h).le
    rw [(hf.supp t).2 (by omega)]
  obtain ⟨a,b,ab,ha,hb,hbad⟩ := locate S f _ nn turn i j ij fall rise
  obtain ⟨eq,l⟩ := hf.minors _ _ _ _ ab ij hbad
  have before : ∀ p, 0 < diff g p → ∀ k, k ≤ p → 0 ≤ diff g k := by
    intro p hp k hk
    by_contra! h
    have : k ≠ p := by intro e; subst k; omega
    have := turn k p (by omega) h
    omega
  have after : ∀ k, b ≤ k → diff g k ≤ 0 := by
    intro k hk
    rcases hk.eq_or_lt with h|h
    · rw [← h]; exact hb.le
    exact turn b k h hb
  by_cases v : 0 < diff g (a+1)
  · refine ⟨a+1,Or.inr (by omega),v,before _ v,fun k hk => after k (by omega)⟩
  refine ⟨a,Or.inl eq,ha,before a ha,?_⟩
  intro k hk
  by_cases e : k=a+1
  · rw [e]; omega
  exact after k (by omega)

def window (l u : ℤ) := (range (u-l).toNat).image (fun t : ℕ => l+t+1)
theorem mem_window (k l u : ℤ) : k ∈ window l u ↔ l < k ∧ k ≤ u := by
  simp only [window,mem_image,mem_range]
  constructor
  · rintro ⟨t,h,rfl⟩; omega
  · intro h; exact ⟨(k-l-1).toNat, by omega, by omega⟩

theorem telescope (A : ZSeq) (l u : ℤ) (le : l ≤ u) :
    ∑ k ∈ window l u, diff A k = A u - A l := by
  suffices h : ∀ n : ℕ, ∑ k ∈ window l (l+n), diff A k = A (l+n) - A l by
    simpa only [show l+((u-l).toNat:ℤ)=u by omega] using h (u-l).toNat
  intro n
  induction n with
  | zero => simp [window]
  | succ n ih =>
    rw [show window l (l+((n+1:ℕ):ℤ)) = insert (l+((n+1:ℕ):ℤ)) (window l (l+n)) by
          ext k; simp only [mem_window,mem_insert]; omega, sum_insert (by rw [mem_window]; omega),ih]
    unfold diff
    push_cast
    rw [show l+((n:ℤ)+1)-1=l+n by omega]
    omega

theorem flat (f g : ZSeq) (d : ℤ) (hf : Edge f d)
    (l u p j : ℤ) (h0 : g l=0) (lp : l<p) (uj : j ≤ u)
    (peak : j-p=d ∨ j-p=d-1)
    (left : ∀ k, k ≤ p → 0 ≤ diff g k) (right : ∀ k, p < k → diff g k ≤ 0)
    (rise : 0 < conv (window l u) f (diff g) j) :
    ∀ r, p ≤ r → r ≤ p+d-3 → 4*g p < 5*g r := by
  intro r pr rd
  let w := f (j-p)
  have pen := hf.pen
  have last := hf.last
  have wd := hf.width
  have wp : 0 < w := by unfold w; rcases peak with e|e <;> rw [e] <;> omega
  let A : ZSeq := fun k => if k ≤ p then w*g k else w*(5*g (min k r)-4*g p)
  have cmp : ∀ k : ℤ, f (j-k)*diff g k ≤ diff A k := by
    intro k
    by_cases h : k ≤ p
    · have z : f (j-k) ≤ w := by
        by_cases t : k=p
        · subst k; exact le_rfl
        by_cases b : j-k=d
        · rw [b]; omega
        rw [(hf.supp _).2 (by omega)]; omega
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
        by_cases e : j-k=d-1
        · rw [e]; unfold w; rw [show j-p=d by omega]; omega
        have bulk := hf.bulk (j-k) (by omega) (by omega)
        unfold w; rcases peak with e|e <;> rw [e] <;> omega
      apply le_trans (mul_le_mul_of_nonpos_right big (right k (by omega)))
      unfold diff
      exact le_of_eq (by ring)
    rw [min_eq_right (by omega : r ≤ k),min_eq_right (by omega : r ≤ k-1),sub_self]
    apply mul_nonpos_of_nonneg_of_nonpos _ (right k (by omega))
    by_cases z : 0 ≤ j-k ∧ j-k ≤ d
    · exact ((hf.supp _).1 z).le
    rw [(hf.supp _).2 (by omega)]
  have z : 0 < A u - A l := by
    rw [← telescope A l u (by omega)]
    exact lt_of_lt_of_le rise (sum_le_sum (fun k _ => cmp k))
  simp only [A,if_neg (show ¬ u ≤ p by omega),min_eq_right (show r ≤ u by omega),
    if_pos lp.le,h0,mul_zero,sub_zero] at z
  exact sub_pos.mp (pos_of_mul_pos_right z wp.le)
#print axioms peakLocation
#print axioms flat
end OPAC016

namespace OPAC016
theorem edgeOfCut (f : ZSeq) (d : ℤ) (width : 20 ≤ d)
    (supp : Supported f d) (last : f d=1) (pen : 5 ≤ f (d-1))
    (bulk : ∀ u, 1 ≤ u → u ≤ d-2 → 5*f (d-1) ≤ f u)
    (lc : ∀ i, i ≤ d-2 → f (i-1)*f (i+1) ≤ f i*f i)
    (four : f (d-4) ≤ f (d-3)*f (d-1)) : Edge f d := by
  have tp := cutTP f d supp lc
  have nn : ∀ t, 0 ≤ f t := by
    intro t
    by_cases h : 0 ≤ t ∧ t ≤ d
    · exact ((supp t).1 h).le
    rw [(supp t).2 (by omega)]
  have inner : ∀ x y u v : ℤ, y < d → x ≤ u → u ≤ y → x+y=u+v →
      f x*f y ≤ f u*f v := by
    intro x y u v yd xu uy e
    rcases xu.eq_or_lt with z|z
    · rw [z,show y=v by omega]
    rcases uy.eq_or_lt with t|t
    · rw [t,show x=v by omega,mul_comm]
    have a := tp.2 0 (u-x) u y (by omega) t
    rw [show u-(u-x)=x by omega,show y-(u-x)=v by omega,sub_zero,sub_zero] at a
    simpa only [cut,if_pos yd,if_pos (show x<d by omega),if_pos (show u<d by omega),
      if_pos (show v<d by omega)] using a
  refine ⟨width,supp,last,pen,bulk,?_⟩
  intro a b i j ab ij bad
  have eq : j-a=d := by
    by_cases h : j-a<d
    · exact False.elim (not_lt_of_ge (inner (i-b) (j-a) (i-a) (j-b) h
        (by omega) (by omega) (by omega)) bad)
    by_contra z
    rw [(supp (j-a)).2 (by omega),mul_zero] at bad
    exact (not_lt_of_ge (mul_nonneg (nn _) (nn _))) bad
  refine ⟨eq,?_⟩
  apply le_of_not_gt
  intro low
  have h := inner (i-b) (d-3) (i-b+1) (d-4) (by omega) (by omega) (by omega) (by omega)
  have c := mul_le_mul_of_nonneg_left four (nn (i-b+1))
  rw [← mul_assoc,mul_right_comm] at c
  have s := le_of_mul_le_mul_right (h.trans c) ((supp (d-3)).1 (by omega))
  have step := inner (i-b+1) (d-1) (i-a) (j-b) (by omega) (by omega) (by omega) (by omega)
  rw [eq,last,mul_one] at bad
  exact (not_lt_of_ge (s.trans step)) bad
#print axioms edgeOfCut
end OPAC016
