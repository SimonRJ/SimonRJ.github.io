import OddLocal

/-! Transfer a product of raw rows through the three-to-one slope estimate. -/
namespace MixedSlope
open OPAC016 FiveLocal Finset
set_option maxHeartbeats 1600000

def Slope (f : ZSeq) : Prop :=
  ∀ p, 0 < diff f p → diff f (p+1) < 0 → 3*diff f (p+2) ≤ diff f (p+1)

/-- Reversed tail bounds on the raw product, stated here in forward coordinates. -/
structure Product (h : ZSeq) (d a b c : ℤ) : Prop where
  size : 3 ≤ d
  supp : Supported h d
  last : h d = 1
  first : h (d-1) = a
  next : h (d-2) = b
  third : h (d-3) = c
  slack : c + 3*(b-a*a) ≤ a*b
  lc : ∀ i, i ≤ d-2 → h (i-1)*h (i+1) ≤ h i*h i

theorem addProduct {h : ZSeq} {d a b c : ℤ} (e : Product h d a b c)
    (S : Finset ℤ) (f : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (turn : Turn (diff f)) (tests : Slope f) : Turn (conv S h (diff f)) := by
  by_cases small : b ≤ a*a
  · apply preserve _ _ _ _ turn
    apply tp_of_lc e.supp
    intro i
    by_cases l : i ≤ d-2
    · exact e.lc i l
    by_cases y : i=d-1
    · rw [y,show d-1-1=d-2 by omega,show d-1+1=d by omega,e.last,e.first,e.next,mul_one]
      exact small
    rw [(e.supp (i+1)).2 (by omega),mul_zero]
    exact mul_self_nonneg _
  have a3 := e.slack
  have eg : OddLocal.Tail h d a b c :=
    ⟨e.size,e.supp,e.last,e.first,e.next,e.third,by omega,by omega,e.lc⟩
  intro i j ij fall
  by_contra! rise
  obtain ⟨p,v,pv,hp,hv,bad⟩ := locate S _ _ eg.nn turn i j ij fall rise
  obtain ⟨rfl,rfl,rfl⟩ := eg.onlyValley i j p v ij pv bad
  have after : ∀ k, p < k → diff f k ≤ 0 := by
    intro k hk
    rcases show k=p+1 ∨ p+1<k by omega with z|z
    · rw [z]; exact hv.le
    exact turn _ _ z hv
  have before : 0 ≤ diff f (p-1) := by
    by_contra! z
    exact (not_lt_of_ge (turn (p-1) p (by omega) z)) hp
  have q := eg.cost S f full p before after
  have w := mul_le_mul_of_nonneg_left (tests p hp hv) (sub_nonneg.mpr eg.except)
  have z := mul_le_mul_of_nonpos_right a3 (after (p+2) (by omega))
  have ha := eg.nn (d-1)
  rw [e.first] at ha
  have j := mul_nonneg ha rise.le
  linarith only [q,w,z,j,fall]

/-- Consecutive ratios away from the unique possible inversion. -/
theorem ratios (t x y : ℤ) (ht : 2 ≤ t) (xy : x ≤ y)
    (notInv : x ≠ 2*t-2 ∨ y ≠ 2*t-1) :
    kernel t x * kernel t (y+1) ≤ kernel t (x+1)* kernel t y := by
  rcases xy.eq_or_lt with eq|l
  · rw [eq,mul_comm]
  by_contra! bad
  have v := onlyValley t y (y+1) 0 (y-x) ht (by omega) (by omega)
    (by rw [sub_zero, sub_zero,show y-(y-x)=x by omega,
            show y+1-(y-x)=x+1 by omega,mul_comm (kernel t y)]; exact bad)
  omega

theorem slopeKernel (t z : ℤ) (ht : 2 ≤ t) (hz : 1 ≤ z) (hz' : z ≤ 2*t+1)
    (ok : z ≠ 2*t-1) :
    ∃ a b : ℤ, 0 < b ∧ b ≤ 3*a ∧
      (∀ x, z ≤ x → b*kernel t (x+1) ≤ a*kernel t x) ∧
      (∀ x, x < z → a*kernel t x ≤ b*kernel t (x+1)) := by
  by_cases h : z ≤ 2*t-2
  · refine ⟨kernel t z,kernel t (z-1),?_,?_,?_,?_⟩
    · unfold kernel; split_ifs <;> omega
    · unfold kernel; split_ifs <;> omega
    · intro x hx
      have y := ratios t (z-1) x ht (by omega) (by omega)
      rwa [show z-1+1=z by omega] at y
    intro x hx
    have y := ratios t x (z-1) ht (by omega) (by omega)
    rwa [show z-1+1=z by omega,mul_comm (kernel t x),mul_comm (kernel t (x+1))] at y
  refine ⟨1,2,by omega,by omega,?_,?_⟩
  · intro x hx; unfold kernel; split_ifs <;> omega
  intro x hx; unfold kernel; split_ifs <;> omega

structure Inputs (f : ZSeq) (p : ℤ) : Prop where
  left : ∀ k, k ≤ p → 0 ≤ diff f k
  right : ∀ k, p < k → diff f k ≤ 0
  near : diff f p ≤ diff f (p-1) + 3*diff f (p-2)
  first : 2*diff f (p+2) ≤ diff f (p+1)
  second : 2*diff f (p+3) ≤ diff f (p+2)

theorem compare (S : Finset ℤ) (f : ZSeq) (t p q : ℤ)
    (e : Inputs f p) (ht : 2 ≤ t) (low : p ≤ q) (high : q < p+(2*t+1))
    (ordinary : q+1-p ≠ 2*t-1)
    (drop : conv S (kernel t) (diff f) (q+1) < 0) :
    3*conv S (kernel t) (diff f) (q+2) ≤ conv S (kernel t) (diff f) (q+1) := by
  obtain ⟨a,b,pos,r,l,h⟩ := slopeKernel t (q+1-p) ht (by omega) (by omega) ordinary
  have c : b*conv S (kernel t) (diff f) (q+2) ≤ a*conv S (kernel t) (diff f) (q+1) := by
    unfold conv
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro k _
    rw [←mul_assoc,←mul_assoc,show q+2-k=q+1-k+1 by omega]
    by_cases kp : k ≤ p
    · exact mul_le_mul_of_nonneg_right (l _ (by omega)) (e.left _ kp)
    exact mul_le_mul_of_nonpos_right (h _ (by omega)) (e.right _ (by omega))
  have w := mul_le_mul_of_nonpos_right r drop.le
  apply le_of_mul_le_mul_left _ pos
  linarith only [c,w]

theorem inversion (S : Finset ℤ) (f : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (t p q : ℤ) (e : Inputs f p) (ht : 2 ≤ t) (eq : q+1-p = 2*t-1)
    (drop : conv S (kernel t) (diff f) (q+1) < 0) :
    3*conv S (kernel t) (diff f) (q+2) ≤ conv S (kernel t) (diff f) (q+1) := by
  have c : 5*conv S (kernel t) (diff f) (q+2) - 3*conv S (kernel t) (diff f) (q+1)
      ≤ diff f p-diff f (p-1)-3*diff f (p-2) := by
    rw [←weight S f full p,←weight S f full (p-1),←weight S f full (p-2)]
    unfold conv
    rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_le_sum
    intro k _
    by_cases l : k < p-2
    · rw [show kernel t (q+2-k)=0 by unfold kernel; rw [if_pos (by omega)],
          show kernel t (q+1-k)=0 by unfold kernel; rw [if_pos (by omega)]]
      simp only [spot,if_neg (show p≠k by omega),if_neg (show p-1≠k by omega),
        if_neg (show p-2≠k by omega),mul_zero,zero_mul,sub_zero,le_refl]
    by_cases r : p < k
    · have h : 3*kernel t (q+1-k) ≤ 5*kernel t (q+2-k) := by
        unfold kernel; split_ifs <;> omega
      have w := mul_le_mul_of_nonpos_right h (e.right _ r)
      rw [mul_assoc,mul_assoc] at w
      simp only [spot,if_neg (show p≠k by omega),if_neg (show p-1≠k by omega),
        if_neg (show p-2≠k by omega),mul_zero,sub_zero]
      omega
    have h := tail t ht
    rcases show k=p ∨ k=p-1 ∨ k=p-2 by omega with z|z|z <;> subst k
    · rw [show q+2-p=2*t by omega,eq,h.2.1,h.2.2.1]
      unfold spot; split_ifs <;> omega
    · rw [show q+2-(p-1)=2*t+1 by omega,show q+1-(p-1)=2*t by omega,h.1,h.2.1]
      unfold spot; split_ifs <;> omega
    rw [show kernel t (q+2-(p-2))=0 by unfold kernel; rw [if_pos (by omega)],
        show q+1-(p-2)=2*t+1 by omega,h.1]
    unfold spot; split_ifs <;> omega
  have z := e.near
  omega

theorem last (S : Finset ℤ) (f : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (t p q : ℤ) (e : Inputs f p) (ht : 2 ≤ t) (eq : q=p+(2*t+1)) :
    3*conv S (kernel t) (diff f) (q+2) ≤ conv S (kernel t) (diff f) (q+1) := by
  have c : 3*conv S (kernel t) (diff f) (q+2) - conv S (kernel t) (diff f) (q+1)
      ≤ -diff f (p+1)+diff f (p+2)+3*diff f (p+3) := by
    rw [←weight S f full (p+1),←weight S f full (p+2),←weight S f full (p+3)]
    unfold conv
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_neg_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro k _
    by_cases l : k ≤ p
    · rw [show kernel t (q+2-k)=0 by unfold kernel; rw [if_pos (by omega)],
          show kernel t (q+1-k)=0 by unfold kernel; rw [if_pos (by omega)]]
      simp only [spot,if_neg (show p+1≠k by omega),if_neg (show p+2≠k by omega),
        if_neg (show p+3≠k by omega),mul_zero,zero_mul,sub_zero,neg_zero,add_zero,le_refl]
    by_cases r : p+3 < k
    · have h : kernel t (q+1-k) ≤ 3*kernel t (q+2-k) := by
        unfold kernel; split_ifs <;> omega
      have w := mul_le_mul_of_nonpos_right h (e.right _ (by omega : p<k))
      rw [mul_assoc] at w
      simp only [spot,if_neg (show p+1≠k by omega),if_neg (show p+2≠k by omega),
        if_neg (show p+3≠k by omega),mul_zero,neg_zero,add_zero]
      omega
    have h := tail t ht
    rcases show k=p+1 ∨ k=p+2 ∨ k=p+3 by omega with z|z|z <;> subst k
    · rw [show kernel t (q+2-(p+1))=0 by unfold kernel; rw [if_pos (by omega)],
          show q+1-(p+1)=2*t+1 by omega,h.1]
      unfold spot; split_ifs <;> omega
    · rw [show q+2-(p+2)=2*t+1 by omega,show q+1-(p+2)=2*t by omega,h.1,h.2.1]
      unfold spot; split_ifs <;> omega
    rw [show q+2-(p+3)=2*t by omega,show q+1-(p+3)=2*t-1 by omega,h.2.1,h.2.2.1]
    unfold spot; split_ifs <;> omega
  have z := e.first
  have w := e.second
  have v := e.right (p+3) (by omega)
  omega

theorem afterFives (S : Finset ℤ) (f g : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (t p : ℤ) (e : Inputs f p) (ht : 2 ≤ t)
    (id : diff g = conv S (kernel t) (diff f)) : Slope g := by
  intro q up drop
  rw [id] at up drop ⊢
  have low : p ≤ q := by
    by_contra! a
    have b : 0 ≤ conv S (kernel t) (diff f) (q+1) := by
      apply sum_nonneg
      intro k _
      by_cases v : k ≤ p
      · exact mul_nonneg (nonneg t ht _) (e.left k v)
      rw [show kernel t (q+1-k)=0 by unfold kernel; rw [if_pos (by omega)],zero_mul]
    omega
  have high : q ≤ p+(2*t+1) := by
    by_contra! a
    have b : conv S (kernel t) (diff f) q ≤ 0 := by
      apply sum_nonpos
      intro k _
      by_cases v : p < k
      · exact mul_nonpos_of_nonneg_of_nonpos (nonneg t ht _) (e.right k v)
      rw [show kernel t (q-k)=0 by unfold kernel; rw [if_pos (by omega)],zero_mul]
    omega
  by_cases z : q+1-p = 2*t-1
  · exact inversion S f full t p q e ht z drop
  rcases high.eq_or_lt with q0|q0
  · exact last S f full t p q e ht q0
  exact compare S f t p q e ht low q0 z drop

theorem mixed {h : ZSeq} {d a b c : ℤ} (prod : Product h d a b c)
    (S V : Finset ℤ) (f g : ZSeq) (full : ∀ i, diff f i ≠ 0 → i ∈ S)
    (fullG : ∀ i, diff g i ≠ 0 → i ∈ V)
    (t p : ℤ) (e : Inputs f p) (ht : 2 ≤ t)
    (id : diff g = conv S (kernel t) (diff f))
    (nn : ∀ i, 0 ≤ f i) (turn : Turn (diff f)) (tests : PeakTests f) :
    Turn (conv V h (diff g)) := by
  refine addProduct prod V g fullG ?_ (afterFives S f g full t p e ht id)
  rw [id]
  exact addFives S f full t ht nn turn tests

#print axioms addProduct
#print axioms ratios
#print axioms slopeKernel
#print axioms compare
#print axioms inversion
#print axioms last
#print axioms afterFives
#print axioms mixed

end MixedSlope
