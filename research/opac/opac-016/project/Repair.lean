import CauchyProduct
namespace CauchyProduct
open OPAC016
set_option maxHeartbeats 1400000

/-- The three candidate contributors have a common loss factor Q v n. -/
def pay (v : ZSeq) (n δ a b c : ℤ) :=
  -δ * Q v n + a * minor v (n-0) (n+2)
    + b * minor v (n-1) (n+1) + c * minor v (n-2) (n+1)

theorem payIdentity (v : ZSeq) (n δ a b c : ℤ) :
    v n * pay v n δ a b c =
    Q v n * (a*v (n+1) + b*v (n-1) + c*v (n-2) - δ*v n) +
    a * v (n-1) * Q v (n+1) + b * v (n+1) * Q v (n-1) +
    c * v (n+1) * minor v (n-2) n := by
  unfold pay Q minor
  simp only [sub_zero,add_sub_cancel_right,sub_add_cancel,
    show n-1-1=n-2 by omega,show n-2-1=n-3 by omega,show n+2-1=n+1 by omega,
    show n+1+1=n+2 by omega]
  ring

theorem payNonnegative (v : ZSeq) (n δ a b c : ℤ)
    (nn : ∀ i, 0 ≤ v i) (s : Signs v) (hn : 1 ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (caseB : 3 ≤ n ∨ b=0) (_caseC : 2 ≤ n ∨ c=0)
    (neg : 2 ≤ n ∨ 0 ≤ δ)
    (cover : δ*v n ≤ a*v (n+1) + b*v (n-1) + c*v (n-2)) :
    0 ≤ pay v n δ a b c := by
  have fromSign : ∀ m, 2 ≤ m → 0 ≤ Q v m := by
    intro m hm
    have z := s m (m+1) (by omega) (by omega)
    unfold minor at z
    rw [show m+1-1=m by omega] at z
    exact z
  by_cases bad : 0 < Q v n
  · have hp : 0 < v n := by
      by_contra! w
      have x := mul_nonneg (nn (n-1)) (nn (n+1))
      unfold Q at bad
      rw [show v n=0 from le_antisymm w (nn n),zero_mul] at bad
      omega
    apply nonneg_of_mul_nonneg_right _ hp
    rw [payIdentity]
    have x := mul_nonneg bad.le (sub_nonneg.mpr cover)
    have y := mul_nonneg (mul_nonneg ha (nn (n-1))) (fromSign (n+1) (by omega))
    have w : 0 ≤ b*v (n+1)*Q v (n-1) := by
      rcases caseB with h|rfl
      · exact mul_nonneg (mul_nonneg hb (nn _)) (fromSign (n-1) (by omega))
      simp
    have z := mul_nonneg (mul_nonneg hc (nn (n+1))) (s (n-2) n (by omega) (by omega))
    exact add_nonneg (add_nonneg (add_nonneg x y) w) z
  have x : 0 ≤ -δ*Q v n := by
    rcases neg with h|h
    · rw [show Q v n=0 from le_antisymm (le_of_not_gt bad) (fromSign n h),mul_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have y := mul_nonneg ha (s (n-0) (n+2) (by omega) (by omega))
  have w : 0 ≤ b*minor v (n-1) (n+1) := by
    rcases caseB with h|rfl
    · exact mul_nonneg hb (s _ _ (by omega) (by omega))
    simp
  have z := mul_nonneg hc (s (n-2) (n+1) (by omega) (by omega))
  exact add_nonneg (add_nonneg (add_nonneg x y) w) z

def delta (u : ZSeq) := -minor u 1 2
def lead (u : ZSeq) := minor u 0 2
def lam (u : ZSeq) := minor u 1 3
def rho (u : ZSeq) := minor u 1 4

theorem pairTerms (u v : ZSeq) (m : ℤ) :
    pair u v m 1 2 = -delta u * Q v (m-1) ∧
    pair u v m 0 2 = lead u * minor v (m-1-0) (m-1+2) ∧
    pair u v m 1 3 = lam u * minor v (m-1-1) (m-1+1) ∧
    pair u v m 1 4 = rho u * minor v (m-1-2) (m-1+1) := by
  unfold pair delta Q lead lam rho minor
  simp only [neg_neg,add_sub_cancel_right,sub_zero,sub_add_cancel,
    show m+1-2=m-1 by omega,show m+1-3=m-1-1 by omega,show m+1-4=m-1-2 by omega,
    show m-1+2=m+1 by omega,show m+1-1=m by omega]
  simp

theorem payLeft (u v : ZSeq) (m : ℤ) (hm : 2 ≤ m)
    (nn : ∀ j, 0 ≤ v j) (su : Signs u) (sv : Signs v)
    (neg : 3 ≤ m ∨ 0 ≤ delta u)
    (cover : delta u*v (m-1) ≤ lead u*v m) :
    0 ≤ pair u v m 1 2 + pair u v m 0 2 := by
  obtain ⟨a,b,_,_⟩ := pairTerms u v m
  rw [a,b]
  have z := payNonnegative v (m-1) (delta u) (lead u) 0 0 nn sv (by omega)
    (su _ _ (by omega) (by omega)) le_rfl le_rfl (by omega) (by omega) (by omega)
    (by rw [show m-1+1=m by omega]; simpa using cover)
  simpa only [pay,zero_mul,add_zero] using z

theorem payShort (u v : ZSeq) (m : ℤ) (hm : 3 ≤ m)
    (nn : ∀ j, 0 ≤ v j) (su : Signs u) (sv : Signs v)
    (cover : delta u*v (m-1) ≤ lead u*v m + rho u*v (m-3)) :
    0 ≤ pair u v m 1 2 + pair u v m 0 2 + pair u v m 1 4 := by
  obtain ⟨a,b,_,d⟩ := pairTerms u v m
  rw [a,b,d]
  have z := payNonnegative v (m-1) (delta u) (lead u) 0 (rho u) nn sv (by omega)
    (su _ _ (by omega) (by omega)) le_rfl (su _ _ (by omega) (by omega)) (by omega) (by omega) (by omega)
    (by rw [show m-1+1=m by omega,show m-1-2=m-3 by omega]; simpa using cover)
  simpa only [pay,zero_mul,add_zero] using z

theorem payGroup (u v : ZSeq) (m : ℤ) (hm : 5 ≤ m)
    (nn : ∀ j, 0 ≤ v j) (su : Signs u) (sv : Signs v)
    (cover : delta u*v (m-1) ≤ lead u*v m + lam u*v (m-2) + rho u*v (m-3)) :
    0 ≤ group u v m := by
  obtain ⟨a,b,c,d⟩ := pairTerms u v m
  unfold group
  rw [a,b,c,d]
  apply payNonnegative v (m-1) (delta u) (lead u) (lam u) (rho u) nn sv (by omega)
    (su _ _ (by omega) (by omega)) (su _ _ (by omega) (by omega)) (su _ _ (by omega) (by omega))
    (by omega) (by omega) (by omega)
  rwa [show m-1+1=m by omega,show m-1-1=m-2 by omega,show m-1-2=m-3 by omega]

/-- Linear coefficient comparisons suffice to retain all but the first minor. -/
structure Comparison (u v : ZSeq) : Prop where
  single : 0 ≤ delta u
  shortLeft : ∀ m, 2 ≤ m → m ≤ 4 → delta u*v (m-1) ≤ lead u*v m
  shortRight : ∀ m, 3 ≤ m → m ≤ 4 → delta v*u (m-1) ≤ lead v*u m + rho v*u (m-3)
  longLeft : ∀ m, 5 ≤ m → delta u*v (m-1) ≤ lead u*v m + lam u*v (m-2) + rho u*v (m-3)
  longRight : ∀ m, 5 ≤ m → delta v*u (m-1) ≤ lead v*u m + lam v*u (m-2) + rho v*u (m-3)

theorem keepsExceptFirst {u v : ZSeq} (un : ∀ i, 0 ≤ u i) (vn : ∀ i, 0 ≤ v i)
    (nu : u (-1)=0) (nv : v (-1)=0) (su : Signs u) (sv : Signs v)
    (cmp : Comparison u v) (m : ℤ) (hm : 2 ≤ m) :
    0 ≤ Q (row u v) m := by
  by_cases h : 5 ≤ m
  · exact bothGroups u v m h nu nv su sv (payGroup u v m h vn su sv (cmp.longLeft _ h))
      (payGroup v u m h un sv su (cmp.longRight _ h))
  have left := payLeft u v m hm vn su sv (Or.inr cmp.single)
      (cmp.shortLeft _ hm (by omega))
  by_cases q : 3 ≤ m
  · exact shortGroups u v m q nu nv su sv left
      (payShort v u m q un sv su (cmp.shortRight _ q (by omega)))
  have t : m=2 := by omega
  subst m
  exact firstGroup u v nu nv su sv left

/-- The only minor with unrestricted sign has columns 1 and 2. -/
theorem signsFromRatios {u : ZSeq} {d : ℤ} (supp : Supported u d)
    (nn : ∀ i, 0 ≤ u i) (lc : ∀ i, 2 ≤ i → 0 ≤ Q u i)
    (step : 0 ≤ lam u) : Signs u := by
  intro i j ij ex
  by_cases a : i ≤ 0
  · unfold minor
    rw [(supp (i-1)).2 (by omega),zero_mul,sub_zero]
    exact mul_nonneg (nn _) (nn _)
  by_cases b : d<j
  · unfold minor
    rw [(supp j).2 (by omega),mul_zero,sub_zero]
    exact mul_nonneg (nn _) (nn _)
  have go : ∀ k : ℕ, i < (k:ℤ) → (i ≠ 1 ∨ (k:ℤ) ≠ 2) → (k:ℤ) ≤ d →
      0 ≤ minor u i k := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      push_cast
      intro lt exk kd
      by_cases z : i=k
      · have t := lc i (by omega)
        rw [←z]
        unfold minor
        rwa [show i+1-1=i by omega]
      by_cases y : i=1 ∧ (k:ℤ)=2
      · rw [y.1,y.2]
        exact step
      have g := ih (by omega) (by omega) (by omega)
      have q := lc k (by omega)
      have up := (supp ((k:ℤ)-1)).1 (by omega)
      unfold minor at g ⊢
      unfold Q at q
      rw [show (k:ℤ)+1-1=k by omega]
      have h := mul_nonneg g (nn (k:ℤ))
      have w := mul_nonneg q (nn (i-1))
      apply nonneg_of_mul_nonneg_right _ up
      linarith only [h,w]
  have v := go j.toNat (by omega) (by omega) (by omega)
  rwa [show (j.toNat:ℤ)=j by omega] at v

#print axioms payIdentity
#print axioms payNonnegative
#print axioms keepsExceptFirst
#print axioms signsFromRatios
end CauchyProduct
