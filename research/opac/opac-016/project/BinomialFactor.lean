import CoefficientAlgorithm

/-! Collapse repeated factors to binomial and multiset coefficients. -/
namespace Valley
open Finset
set_option maxHeartbeats 2000000
variable {n r j k b : ℕ} {m : ℕ → ℕ}

def pick (j e t : ℕ) := if j%2=1 then e.choose t else (e+t-1).choose t
def nextExp (j e : ℕ) := if j%2=1 then e else e+1

theorem pick_zero (j e : ℕ) : pick j e 0=1 := by simp [pick]
theorem pick_none (j t : ℕ) : pick j 0 (t+1)=0 := by simp [pick,Nat.choose_eq_zero_of_lt]

theorem pick_step (j e t : ℕ) :
    pick j (e+1) (t+1) = pick j e (t+1)+pick j (nextExp j e) t := by
  unfold pick nextExp
  split
  · rw [Nat.choose_succ_succ,add_comm]
  rw [show e+1+(t+1)-1=e+t+1 by omega,show e+(t+1)-1=e+t by omega,
      show e+1+t-1=e+t by omega,Nat.choose_succ_succ,add_comm]

noncomputable def mon (r j t : ℕ) : Series := AddMonoidAlgebra.single (atom r j t) 1

theorem mon_zero (r j : ℕ) : mon r j 0 = 1 := by
  rw [mon,AddMonoidAlgebra.one_def]
  have e : atom r j 0=0 := by
    apply Prod.ext
    · exact zero_mul _
    funext d
    simp [atom]
  rw [e]

theorem mon_succ (r j t : ℕ) : mon r j 1 * mon r j t = mon r j (t+1) := by
  have e : atom r j 1 + atom r j t=atom r j (t+1) := by
    apply Prod.ext
    · simp [atom,Nat.succ_mul,add_comm]
    funext d
    by_cases h : r=d <;> simp [atom,h,add_comm]
  rw [mon,mon,mon,AddMonoidAlgebra.single_mul_single,e,one_mul]

theorem geometric (n r j : ℕ) (even : j%2≠1) :
    factor n r j + mon r j (n+2) = 1 + mon r j 1 * factor n r j := by
  rw [factor,powers,if_neg even]
  change (∑ t ∈ range (n+2),mon r j t)+mon r j (n+2)=
    1+mon r j 1*(∑ t ∈ range (n+2),mon r j t)
  rw [←sum_range_succ,sum_range_succ',mul_sum,mon_zero,add_comm]
  simp_rw [mon_succ]

theorem exterior (n r j : ℕ) (odd : j%2=1) :
    factor n r j = 1 + mon r j 1 := by
  rw [factor,powers,if_pos odd]
  change ∑ t ∈ range 2, mon r j t=_
  rw [sum_range_succ,sum_range_one,mon_zero]

noncomputable def evaluate (n r j e : ℕ) (S : Series) (k : ℕ) (m : ℕ → ℕ) :=
  (factor n r j ^ e * S : Series) (k,m)

theorem pair_apply (F G : Series) (x : Profile) : (F+G : Series) x=F x+G x := rfl

theorem lift_one (r j : ℕ) (S : Series) (k : ℕ) (m : ℕ → ℕ) :
    (mon r j 1 * S : Series) (k,m) =
      if j≤k ∧ 1≤m r then S (k-j,debit m r 1) else 0 := by
  rw [mon,single_payment,one_mul]

theorem evaluate_step (n r j e : ℕ) (S : Series) (k : ℕ) (m : ℕ → ℕ) (h : m r≤n+1) :
    evaluate n r j (e+1) S k m = evaluate n r j e S k m +
      if j≤k ∧ 1≤m r then evaluate n r j (nextExp j e) S (k-j) (debit m r 1) else 0 := by
  unfold evaluate nextExp
  by_cases odd : j%2=1
  · rw [if_pos odd,pow_succ',mul_assoc]
    conv_lhs => arg 1;lhs;rw [exterior _ _ _ odd]
    rw [add_mul,one_mul,pair_apply,lift_one]
  rw [if_neg odd]
  let F := factor n r j ^ e * S
  have eq := congrArg (fun X : Series => (X*F : Series) (k,m)) (geometric n r j odd)
  dsimp only at eq
  rw [add_mul,add_mul,one_mul,mul_assoc (mon r j 1),pair_apply,pair_apply,lift_one,
    mon,single_payment,if_neg (show ¬((n+2)*j≤k ∧ n+2≤m r) by omega),add_zero] at eq
  rw [pow_succ',mul_assoc]
  exact eq

noncomputable def pay (S : Series) (r j t k : ℕ) (m : ℕ → ℕ) :=
  if t*j≤k ∧ t≤m r then S (k-t*j,debit m r t) else 0

theorem pay_zero (S : Series) (r j k : ℕ) (m : ℕ → ℕ) : pay S r j 0 k m=S (k,m) := by
  have e : debit m r 0 = m := by funext d;simp [debit]
  simp [pay,e]

theorem pay_succ (S : Series) (r j t k : ℕ) (m : ℕ → ℕ) :
    pay S r j (t+1) k m = if j≤k ∧ 1≤m r then pay S r j t (k-j) (debit m r 1) else 0 := by
  have e : debit m r (t+1) = debit (debit m r 1) r t := by
    funext d
    unfold debit
    split <;> omega
  unfold pay
  rw [Nat.succ_mul,e,show k-(t*j+j)=k-j-t*j by omega,show debit m r 1 r=m r-1 by simp [debit]]
  split_ifs <;> first | rfl | omega

noncomputable def weighted (S : Series) (r j e k : ℕ) (m : ℕ → ℕ) :=
  ∑ t ∈ range (m r+1), pick j e t * pay S r j t k m

theorem weighted_step (S : Series) (r j e k : ℕ) (m : ℕ → ℕ) :
    weighted S r j (e+1) k m = weighted S r j e k m +
      if j≤k ∧ 1≤m r then weighted S r j (nextExp j e) (k-j) (debit m r 1) else 0 := by
  unfold weighted
  rw [sum_range_succ',sum_range_succ' _ (m r)]
  simp_rw [pick_step,add_mul,pay_succ,pick_zero,one_mul]
  rw [sum_add_distrib]
  by_cases z : j≤k ∧ 1≤m r
  · simp only [if_pos z,show debit m r 1 r+1=m r by simp [debit];omega]
    rw [add_right_comm]
  simp [z]

theorem binomial_factor (n r j e : ℕ) (S : Series) (k : ℕ) (m : ℕ → ℕ) (h : m r≤n+1) :
    evaluate n r j e S k m = weighted S r j e k m := by
  induction e generalizing k m with
  | zero =>
    rw [evaluate,pow_zero,one_mul,weighted,sum_range_succ']
    simp [pick_none,pick_zero,pay_zero]
  | succ e ih =>
    induction hz : m r generalizing m k with
    | zero =>
      rw [evaluate_step _ _ _ _ _ _ _ h,weighted_step,ih k m h]
      simp [hz]
    | succ a inner =>
      rw [evaluate_step _ _ _ _ _ _ _ h,weighted_step,ih k m h]
      have z : debit m r 1 r=a := by simp [debit,hz]
      have u : debit m r 1 r≤n+1 := by omega
      unfold nextExp
      split
      · split
        · rw [ih _ _ u]
        rw [inner _ _ u z]
      rfl

#print axioms pick_step
#print axioms evaluate_step
#print axioms weighted_step
#print axioms binomial_factor
end Valley
