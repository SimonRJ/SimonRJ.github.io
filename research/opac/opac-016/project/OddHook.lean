import OddLocal
namespace OddHook
open Finset OPAC016
set_option maxHeartbeats 1000000

/-- W(j) is the next reversed entry minus a times the current one. -/
def W (h : ZSeq) (d a : ℤ) : ZSeq := fun j => h (d-j-1) - a*h (d-j)

structure EdgeData (h : ZSeq) (d a : ℤ) : Prop where
  edge : Edge h d
  first : h (d-1) = a
  lc : ∀ i, i ≤ d-2 → h (i-1)*h (i+1) ≤ h i*h i
  four : h (d-4) ≤ a*h (d-3)
  alpha : 0 ≤ W h d a 1
  gap : 8 * W h d a 1 + 4 * max (W h d a 2) 0 ≤ -(2*W h d a 3) - W h d a 4

variable {h : ZSeq} {d a : ℤ}
theorem EdgeData.nn (e : EdgeData h d a) (x : ℤ) : 0 ≤ h x := by
  by_cases c : 0 ≤ x ∧ x ≤ d
  · exact ((e.edge.supp x).1 c).le
  rw [(e.edge.supp x).2 (by omega)]

theorem EdgeData.pos (e : EdgeData h d a) : 0 ≤ a := by
  rw [←e.first]
  exact e.nn _

theorem EdgeData.low (e : EdgeData h d a) (j : ℤ) (hj : j ≤ 1) : 0 ≤ W h d a j := by
  by_cases l : j < 0
  · unfold W
    rw [(e.edge.supp (d-j)).2 (by omega),mul_zero,sub_zero]
    exact e.nn _
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · unfold W
    rw [sub_zero,e.edge.last,e.first,mul_one,sub_self]
  exact e.alpha

theorem EdgeData.high (e : EdgeData h d a) (j : ℤ) (hj : 3 ≤ j) : W h d a j ≤ 0 := by
  have s := e.edge.width
  unfold W
  apply sub_nonpos.mpr
  have f := e.edge
  have u : h (d-4) ≤ a*h (d-3) := by
    -- This comparison follows from the full edge condition in its input form.
    exact e.four
  rcases hj.eq_or_lt with eq|lt
  · subst j
    rwa [show d-3-1=d-4 by omega]
  have t := (cutTP h d e.edge.supp e.lc).2 0 1 (d-j) (d-3) (by omega) (by omega : d-j < d-3)
  simp only [sub_zero,cut,if_pos (show d-j-1<d by omega), if_pos (show d-3<d by omega),
    if_pos (show d-j<d by omega),if_pos (show d-4<d by omega),show d-3-1=d-4 by omega] at t
  have w := mul_le_mul_of_nonneg_left u (e.nn (d-j))
  apply le_of_mul_le_mul_right _ ((e.edge.supp (d-3)).1 (by omega))
  linarith only [t,w]

theorem sum4 (S : Finset ℤ) (f w : ZSeq) (p : ℤ)
    (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (others : ∀ k, k ≤ p ∨ p+4 < k → 0 ≤ w k * diff f k) :
    w (p+1)*diff f (p+1)+w (p+2)*diff f (p+2)+w (p+3)*diff f (p+3)+w (p+4)*diff f (p+4)
      ≤ ∑ k ∈ S, w k * diff f k := by
  rw [←FiveLocal.weight S f full (p+1),←FiveLocal.weight S f full (p+2),
      ←FiveLocal.weight S f full (p+3),←FiveLocal.weight S f full (p+4)]
  rw [mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  unfold FiveLocal.spot
  by_cases b : k ≤ p ∨ p+4 < k
  · simp only [if_neg (show p+1≠k by omega),if_neg (show p+2≠k by omega),
      if_neg (show p+3≠k by omega),if_neg (show p+4≠k by omega),mul_zero,add_zero]
    exact others k b
  rcases show k=p+1 ∨ k=p+2 ∨ k=p+3 ∨ k=p+4 by omega with rfl|rfl|rfl|rfl <;> simp

/-- First four drops from the leftmost mode. -/
def Drops (f : ZSeq) (p : ℤ) : Prop :=
  ∀ j : ℤ, 1 ≤ j → j ≤ 3 → 2*diff f (p+(j+1)) ≤ diff f (p+j)

theorem cost (α β γ η u v w y : ℤ) (ha : 0 ≤ α)
    (gap : 8*α+4*max β 0 ≤ -2*γ-η) (hv : v ≤ 0)
    (h : 2*v ≤ u) (g : 2*w ≤ v) (e : 2*y ≤ w)
    (hη : η ≤ 0) : 0 ≤ α*u+β*v+γ*w+η*y := by
  have r := mul_le_mul_of_nonneg_left h ha
  have b := mul_le_mul_of_nonpos_right (le_max_left β 0) hv
  have c := mul_le_mul_of_nonneg_left g (show 0 ≤ 2*α+max β 0 by omega)
  have d := mul_le_mul_of_nonpos_left e hη
  have q := mul_le_mul_of_nonpos_right gap (show w ≤ 0 by omega)
  linarith only [r,b,c,d,q]

theorem EdgeData.compare (e : EdgeData h d a) (S : Finset ℤ) (f : ZSeq)
    (full : ∀ i, diff f i ≠ 0 → i ∈ S) (p : ℤ)
    (before : ∀ k, k ≤ p → 0 ≤ diff f k) (after : ∀ k, p < k → diff f k ≤ 0)
    (drops : Drops f p) (j : ℤ) (hj : j=0 ∨ j=1) :
    a*conv S h (diff f) (p+d-j) ≤ conv S h (diff f) (p+d-j-1) := by
  let w : ZSeq := fun k => W h d a (k-p+j)
  have others : ∀ k, k ≤ p ∨ p+4 < k → 0 ≤ w k * diff f k := by
    intro k h
    rcases h with l|r
    · exact mul_nonneg (e.low _ (by omega)) (before k l)
    exact mul_nonneg_of_nonpos_of_nonpos (e.high _ (by omega)) (after k (by omega))
  have bound := sum4 S f w p full others
  apply sub_nonneg.mp
  unfold conv
  rw [mul_sum,←sum_sub_distrib]
  have id : (∑ k ∈ S, w k * diff f k) =
      ∑ k ∈ S, (h (p+d-j-1-k)*diff f k - a*(h (p+d-j-k)*diff f k)) := by
    apply sum_congr rfl
    intro k _
    unfold w W
    rw [show d-(k-p+j)-1=p+d-j-1-k by omega,show d-(k-p+j)=p+d-j-k by omega]
    ring
  rw [←id]
  apply le_trans _ bound
  have h1 := drops 1 (by omega) (by omega)
  have h2 := drops 2 (by omega) (by omega)
  have h3 := drops 3 (by omega) (by omega)
  have gap := e.gap
  have α := e.alpha
  rcases hj with rfl|rfl
  · simp only [w, add_sub_cancel_left,add_zero]
    exact cost _ _ _ _ _ _ _ _ α (by simpa only [neg_mul] using gap) (after _ (by omega))
      h1 h2 h3 (e.high _ (by omega))
  · simp only [w, add_sub_cancel_left]
    have tail := mul_nonneg_of_nonpos_of_nonpos (e.high 5 (by omega)) (after (p+4) (by omega))
    have c := cost 0 (W h d a 2) (W h d a 3) (W h d a 4) 0 (diff f (p+1))
      (diff f (p+2)) (diff f (p+3)) le_rfl (by omega) (after _ (by omega))
      (by have := after (p+1) (by omega); omega) h1 h2 (e.high _ (by omega))
    simp only [show (1:ℤ)+1=2 by omega,show (2:ℤ)+1=3 by omega,
       show (3:ℤ)+1=4 by omega,show (4:ℤ)+1=5 by omega]
    linarith only [tail,c]

def PeakTest (f : ZSeq) : Prop :=
  ∀ p, 0 < diff f p → (∀ k, p < k → diff f k ≤ 0) → Drops f p

theorem addHook (e : EdgeData h d a) (S : Finset ℤ) (f : ZSeq)
    (full : ∀ i, diff f i ≠ 0 → i ∈ S) (turn : Turn (diff f)) (tests : PeakTest f) :
    Turn (conv S h (diff f)) := by
  intro i j ij fall
  by_contra! rise
  obtain ⟨u,v,uv,hu,hv,bad⟩ := locate S _ _ e.nn turn i j ij fall rise
  obtain ⟨eq,lo⟩ := e.edge.minors u v i j uv ij bad
  have after : ∀ k, v ≤ k → diff f k ≤ 0 := by
    intro k h
    rcases h.eq_or_lt with q|q
    · rw [←q]; exact hv.le
    exact turn _ _ q hv
  have peak : ∃ p, u ≤ p ∧ p < v ∧ 0 < diff f p ∧ ∀ k, p < k → diff f k ≤ 0 := by
    by_cases test : 0 < diff f (u+1)
    · have w : u+1 ≠ v := by intro q; rw [q] at test; omega
      exact ⟨u+1,by omega,by omega,test,fun k hk => after _ (by omega)⟩
    refine ⟨u,le_rfl,uv,hu,?_⟩
    intro k hk
    by_cases w : k=u+1
    · rw [w]; omega
    exact after _ (by omega)
  obtain ⟨p,up,pv,hp,hk⟩ := peak
  have before : ∀ k, k ≤ p → 0 ≤ diff f k := by
    intro k h
    by_contra! neg
    have w : k ≠ p := by intro q; rw [q] at neg; omega
    exact (not_lt_of_ge (turn _ _ (by omega : k<p) neg)) hp
  have comp := e.compare S f full p before hk (tests p hp hk)
  have c0 := comp 0 (by omega)
  have c1 := comp 1 (by omega)
  rw [sub_zero] at c0
  have m := mul_nonneg e.pos rise.le
  rcases show j=p+d ∨ j=p+d-1 by omega with q|q
  · rw [q] at rise m
    have n := mul_nonneg e.pos (m.trans c0)
    rcases show i=p+d-1 ∨ i=p+d-1-1 by omega with z|z <;> rw [z] at fall <;> omega
  rw [q] at rise m
  rw [show i=p+d-1-1 by omega] at fall
  omega

#print axioms EdgeData.high
#print axioms EdgeData.compare
#print axioms addHook
end OddHook
