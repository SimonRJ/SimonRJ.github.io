import Plateau

namespace CauchyProduct
open OPAC016 Finset
set_option maxHeartbeats 2200000

/-- Adjacent-row determinant in columns i,j. -/
def minor (u : ZSeq) (i j : ℤ) := u i * u (j-1) - u (i-1) * u j
def Q (u : ZSeq) (m : ℤ) := u m * u m - u (m-1) * u (m+1)
def pair (u v : ZSeq) (m i j : ℤ) :=
  minor u i j * minor v (m+1-j) (m+1-i)
def triangle (s : Finset ℤ) (F : ℤ → ℤ → ℤ) :=
  ∑ i ∈ s, ∑ j ∈ s, if i<j then F i j else 0

def I (m : ℤ) := window (-1) m
def row (u v : ZSeq) : ZSeq := fun m => ∑ i ∈ I m, u i * v (m-i)

theorem pairEq (u v : ZSeq) (m i j : ℤ) :
    pair u v m i j =
    (u i*v (m-i))*(u (j-1)*v (m+1-j)) -
    (u i*v (m+1-i))*(u (j-1)*v (m-j)) +
    ((u j*v (m-j))*(u (i-1)*v (m+1-i)) -
    (u j*v (m+1-j))*(u (i-1)*v (m-i))) := by
  unfold pair minor
  rw [show m+1-i-1=m-i by omega,show m+1-j-1=m-j by omega]
  ring

theorem symmetric (u v : ZSeq) (m i j : ℤ) :
    pair u v m i j = pair u v m j i := by
  rw [pairEq,pairEq]
  ring

theorem diagonal (u v : ZSeq) (m i : ℤ) : pair u v m i i = 0 := by
  unfold pair minor
  ring

theorem cb (s : Finset ℤ) (u v : ZSeq) (m : ℤ) :
    triangle s (pair u v m) =
    (∑ i ∈ s, u i*v (m-i))*(∑ j ∈ s, u (j-1)*v (m+1-j)) -
    (∑ i ∈ s, u i*v (m+1-i))*(∑ j ∈ s, u (j-1)*v (m-j)) := by
  let F := fun i j : ℤ => (u i*v (m-i))*(u (j-1)*v (m+1-j)) -
    (u i*v (m+1-i))*(u (j-1)*v (m-j))
  have w : (∑ i ∈ s, ∑ j ∈ s, pair u v m i j) = 2*triangle s (pair u v m) := by
    unfold triangle
    rw [two_mul]
    conv => rhs; rhs; rw [sum_comm]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rcases lt_trichotomy i j with h|h|h
    · rw [if_pos h,if_neg (by omega),add_zero]
    · subst j; simp [diagonal]
    rw [if_pos h,if_neg (by omega),zero_add,symmetric]
  have a : (∑ i ∈ s, ∑ j ∈ s, pair u v m i j) = 2*(∑ i ∈ s, ∑ j ∈ s, F i j) := by
    rw [two_mul]
    conv => rhs; rhs; rw [sum_comm]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    exact pairEq u v m i j
  have e : triangle s (pair u v m) = ∑ i ∈ s, ∑ j ∈ s, F i j := by omega
  rw [e]
  unfold F
  simp only [sum_sub_distrib,←mul_sum,←sum_mul]

theorem memI (i m : ℤ) : i ∈ I m ↔ 0 ≤ i ∧ i ≤ m := by
  rw [I,mem_window]; omega

theorem shifted (u v : ZSeq) (m : ℤ) (nu : u (-1)=0) :
    ∑ i ∈ I (m+1),u (i-1)*v (m+1-i) = row u v m := by
  let J := (I (m+1)).erase 0
  have e : (∑ i ∈ I (m+1),u (i-1)*v (m+1-i)) =
      ∑ i ∈ J,u (i-1)*v (m+1-i) := by
    symm
    apply sum_subset (erase_subset _ _)
    intro i hi hn
    have : i = 0 := by
      simp only [J,mem_erase,hi,and_true,not_not] at hn
      exact hn
    subst i
    simp [nu]
  rw [e]
  unfold row
  apply sum_bij (fun i _ => i-1)
  · intro i hi
    simp only [J,mem_erase,memI] at hi
    rw [memI]
    omega
  · intro i hi j hj eq; omega
  · intro i hi
    rw [memI] at hi
    refine ⟨i+1,?_,by omega⟩
    simp only [J,mem_erase,memI]; omega
  intro i hi
  rw [show m-(i-1)=m+1-i by omega]

theorem extend (w v : ZSeq) (m : ℤ) (nv : v (-1)=0) :
    ∑ i ∈ I (m+1),w i*v (m-i) = ∑ i ∈ I m,w i*v (m-i) := by
  symm
  apply sum_subset
  · intro i hi; rw [memI] at *; omega
  intro i hi hn
  rw [memI] at hi hn
  rw [show m-i= -1 by omega,nv,mul_zero]

theorem cauchyBinet (u v : ZSeq) (m : ℤ) (nu : u (-1)=0) (nv : v (-1)=0) :
    Q (row u v) m = triangle (I (m+1)) (pair u v m) := by
  rw [cb,shifted u v m nu,extend u v m nv,extend (fun i => u (i-1)) v m nv]
  have a := shifted u v (m-1) nu
  rw [show m-1+1=m by omega] at a
  rw [a]
  unfold Q row
  ring

def indices (m : ℤ) := ((I (m+1)) ×ˢ (I (m+1))).filter (fun x => x.1 < x.2)
def val (u v : ZSeq) (m : ℤ) (x : ℤ × ℤ) := pair u v m x.1 x.2

theorem expand (u v : ZSeq) (m : ℤ) (nu : u (-1)=0) (nv : v (-1)=0) :
    Q (row u v) m = ∑ x ∈ indices m, val u v m x := by
  rw [cauchyBinet _ _ _ nu nv]
  unfold indices
  rw [sum_filter,sum_product]
  rfl

theorem mirror (u v : ZSeq) (m i j : ℤ) :
    pair u v m (m+1-j) (m+1-i) = pair v u m i j := by
  unfold pair
  rw [show m+1-(m+1-i)=i by omega,show m+1-(m+1-j)=j by omega,mul_comm]

def Signs (u : ZSeq) : Prop :=
  ∀ i j : ℤ, i < j → (i ≠ 1 ∨ j ≠ 2) → 0 ≤ minor u i j

theorem subset (u v : ZSeq) (m : ℤ) (nu : u (-1)=0) (nv : v (-1)=0)
    (su : Signs u) (sv : Signs v) (T : Finset (ℤ × ℤ)) (sub : T ⊆ indices m)
    (first : (1,2) ∈ T) (second : (m-1,m) ∈ T) :
    ∑ x ∈ T, val u v m x ≤ Q (row u v) m := by
  rw [expand _ _ _ nu nv]
  apply sum_le_sum_of_subset_of_nonneg sub
  rintro ⟨i,j⟩ hi hn
  have q : i < j := (mem_filter.mp hi).2
  have x : i ≠ 1 ∨ j ≠ 2 := by
    by_contra! t
    exact hn (by rwa [t.1,t.2])
  have y : m+1-j ≠ 1 ∨ m+1-i ≠ 2 := by
    by_contra! t
    exact hn (by rwa [show i=m-1 by omega,show j=m by omega])
  exact mul_nonneg (su i j q x) (sv _ _ (by omega) y)

def group (u v : ZSeq) (m : ℤ) :=
  pair u v m 1 2 + pair u v m 0 2 + pair u v m 1 3 + pair u v m 1 4

theorem bothGroups (u v : ZSeq) (m : ℤ) (hm : 5 ≤ m) (nu : u (-1)=0) (nv : v (-1)=0)
    (su : Signs u) (sv : Signs v) (left : 0 ≤ group u v m) (right : 0 ≤ group v u m) :
    0 ≤ Q (row u v) m := by
  let T : Finset (ℤ × ℤ) := {(1,2),(0,2),(1,3),(1,4),
       (m-1,m),(m-1,m+1),(m-2,m),(m-3,m)}
  have sub : T ⊆ indices m := by
    rintro ⟨i,j⟩ h
    simp only [T,mem_insert,mem_singleton,Prod.mk.injEq] at h
    simp only [indices,mem_filter,mem_product,memI]
    omega
  apply le_trans _ (subset u v m nu nv su sv T sub (by simp [T]) (by simp [T]))
  unfold T
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton,Prod.mk.injEq]; omega)]
  rw [sum_singleton]
  simp only [val]
  have a := mirror u v m 1 2
  have b := mirror u v m 0 2
  have c := mirror u v m 1 3
  have d := mirror u v m 1 4
  simp only [add_sub_cancel_right,sub_zero,show m+1-2=m-1 by omega,
    show m+1-3=m-2 by omega,show m+1-4=m-3 by omega] at a b c d
  unfold group at *
  linarith only [a,b,c,d,left,right]

theorem shortGroups (u v : ZSeq) (m : ℤ) (hm : 3 ≤ m) (nu : u (-1)=0) (nv : v (-1)=0)
    (su : Signs u) (sv : Signs v)
    (left : 0 ≤ pair u v m 1 2 + pair u v m 0 2)
    (right : 0 ≤ pair v u m 1 2 + pair v u m 0 2 + pair v u m 1 4) :
    0 ≤ Q (row u v) m := by
  let T : Finset (ℤ × ℤ) := {(1,2),(0,2),(m-1,m),(m-1,m+1),(m-3,m)}
  have sub : T ⊆ indices m := by
    rintro ⟨i,j⟩ h
    simp only [T,mem_insert,mem_singleton,Prod.mk.injEq] at h
    simp only [indices,mem_filter,mem_product,memI]
    omega
  apply le_trans _ (subset u v m nu nv su sv T sub (by simp [T]) (by simp [T]))
  unfold T
  repeat' rw [sum_insert (by simp only [mem_insert,mem_singleton,Prod.mk.injEq]; omega)]
  rw [sum_singleton]
  simp only [val]
  have a := mirror u v m 1 2
  have b := mirror u v m 0 2
  have d := mirror u v m 1 4
  simp only [add_sub_cancel_right,sub_zero,show m+1-2=m-1 by omega,
    show m+1-4=m-3 by omega] at a b d
  linarith only [a,b,d,left,right]

theorem firstGroup (u v : ZSeq) (nu : u (-1)=0) (nv : v (-1)=0)
    (su : Signs u) (sv : Signs v)
    (left : 0 ≤ pair u v 2 1 2 + pair u v 2 0 2) :
    0 ≤ Q (row u v) 2 := by
  let T : Finset (ℤ × ℤ) := {(1,2),(0,2)}
  have sub : T ⊆ indices 2 := by
    rintro ⟨i,j⟩ h
    simp only [T,mem_insert,mem_singleton,Prod.mk.injEq] at h
    simp only [indices,mem_filter,mem_product,memI]
    omega
  apply le_trans _ (subset u v 2 nu nv su sv T sub (by simp [T]) (by decide))
  unfold T
  rw [sum_insert (by decide),sum_singleton]
  exact left

#print axioms cauchyBinet
#print axioms bothGroups
#print axioms shortGroups
#print axioms firstGroup
end CauchyProduct
