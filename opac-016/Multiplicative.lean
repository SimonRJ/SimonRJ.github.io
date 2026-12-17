import Join

/-!
Multiplicativity of the signed permutation rows over disjoint cycle lengths.
The ambient permutation sizes are n+1 and t+1, hence combined index n+t+1.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev SplitAt (n t : ℕ) (m u : ℕ → ℕ) (k : ℕ) :=
  Σ i : Fin (k+1), Assignment n m i.val × Assignment t u (k-i.val)

variable {n t k : ℕ} {m u : ℕ → ℕ}

def glue (h : Apart m u) (p : SplitAt n t m u k) :
    Assignment (n+t+1) (m+u) k :=
  ⟨p.2.1.val+p.2.2.val,by
    have a:= (combine h p.2.1 p.2.2).property
    exact ⟨a.1,a.2.1,a.2.2.1.trans (Nat.add_sub_of_le (show p.1.val≤k by omega)),a.2.2.2⟩⟩

theorem glue_injective (h : Apart m u) :
    Function.Injective (glue (n:=n) (t:=t) (k:=k) h) := by
  rintro ⟨i,x,y⟩ ⟨j,z,w⟩ eq
  have e : x.val+y.val=z.val+w.val := congrArg Subtype.val eq
  have a : x.val=z.val := by
    have g:=congrArg (portion m) e
    rwa [portion_add h x.property.1 x.property.2.2.2 y.property.1 y.property.2.2.2,
      portion_add h z.property.1 z.property.2.2.2 w.property.1 w.property.2.2.2] at g
  have b : y.val=w.val := by
    rw [a] at e
    exact add_left_cancel e
  have c : i=j := Fin.ext (x.property.2.2.1.symm.trans
    ((congrArg (slotCharge n) a).trans z.property.2.2.1))
  subst j
  rw [show x=z from Subtype.ext a,show y=w from Subtype.ext b]

theorem glue_surjective (p : Partition n m) (q : Partition t u) (h : Apart m u) :
    Function.Surjective (glue (n:=n) (t:=t) (k:=k) h) := by
  intro z
  obtain ⟨a,_,c,d⟩ := z.property
  have i : n≤n+t+1 := by omega
  have j : t≤n+t+1 := by omega
  have ds : slotType (n+t+1) z.val = u + m := by rw [d,add_comm]
  have e := portion_sum h a d
  have f := join_charge (portion_allowed p a) (portion_allowed q a) i j
  rw [e,c] at f
  let l : Fin (k+1) := ⟨slotCharge n (portion m z.val),by omega⟩
  let x : Assignment n m l.val := subassignment p h a d i
  have v : k-l.val=slotCharge t (portion u z.val) := by unfold l;simp only;omega
  let b := subassignment q h.flip a ds j
  let w : Assignment t u (k-l.val) :=
    ⟨b.val,by rw [v];exact b.property⟩
  exact ⟨⟨l,x,w⟩,Subtype.ext e⟩

def joinEquiv (p : Partition n m) (q : Partition t u) (h : Apart m u) (k : ℕ) :
    SplitAt n t m u k ≃ Assignment (n+t+1) (m+u) k :=
  Equiv.ofBijective (glue h) ⟨glue_injective h,glue_surjective p q h⟩

local instance finiteAssignment (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    Fintype (Assignment n m k) := Fintype.ofEquiv _ (labelEquiv n m k)

theorem signed_eq_assignment (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    signedRow n m k = Fintype.card (Assignment n m k) := by
  rw [signed_eq_raw]
  exact congrArg Nat.cast (Fintype.card_congr (labelEquiv n m k))

/-- Convolution over two disjoint cycle-size supports. -/
theorem signed_multiplicative (p : Partition n m) (q : Partition t u) (h : Apart m u) (k : ℕ) :
    signedRow (n+t+1) (m+u) k =
      ∑ i ∈ range (k+1), signedRow n m i * signedRow t u (k-i) := by
  rw [signed_eq_assignment,←Fintype.card_congr (joinEquiv p q h k),
    Fintype.card_sigma,Nat.cast_sum]
  simp_rw [Fintype.card_prod,Nat.cast_mul,←signed_eq_assignment]
  exact Fin.sum_univ_eq_sum_range (fun i => signedRow n m i * signedRow t u (k-i)) (k+1)

/-- Only one copy of (1+x) is removed from the joint raw row. -/
theorem hook_multiplicative (p : Partition n m) (q : Partition t u) (h : Apart m u) (k : ℕ) :
    hookRow (n+t+1) (m+u) k =
      ∑ i ∈ range (k+1), hookRow n m i * signedRow t u (k-i) := by
  induction k with
  | zero =>
    rw [←signed_zero,signed_multiplicative p q h]
    simp [signed_zero]
  | succ k ih =>
    have v:=signed_multiplicative p q h (k+1)
    rw [signed_succ,ih] at v
    conv_rhs at v =>
      rw [sum_range_succ']
    simp only [signed_succ,Nat.succ_sub_succ_eq_sub,add_mul,sum_add_distrib,signed_zero,
      Nat.sub_zero] at v
    rw [sum_range_succ']
    simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,signed_succ]
    omega

theorem Partition.plus (p : Partition n m) (q : Partition t u) :
    Partition (n+t+1) (m+u) := by
  refine ⟨by simp [p.1,q.1],?_,?_⟩
  · intro d hd
    rw [Pi.add_apply,p.2.1 d (by omega),q.2.1 d (by omega),zero_add]
  have wide {a : ℕ} {w : ℕ → ℕ} (hw : Partition a w) (le : a≤n+t+1) :
      ∑ d ∈ range (n+t+1+2), d*w d=a+1 := by
    apply Eq.trans _ hw.2.2
    symm
    apply sum_subset (range_mono (by omega))
    intro d _ out
    rw [mem_range] at out
    rw [hw.2.1 d (by omega),mul_zero]
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  rw [wide p (by omega),wide q (by omega)]
  omega

#print axioms hook_multiplicative
#print axioms Partition.plus
#print axioms glue_injective
#print axioms glue_surjective
#print axioms joinEquiv
#print axioms signed_multiplicative
end
end Valley
