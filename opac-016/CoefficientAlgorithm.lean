import LabelAlgorithm

/-!
Executable coefficients of the grouped product and the original permutation
row. This direct method establishes correctness independently of any
optimised coefficient algorithm used for the numerical searches.
-/
namespace Valley
open Finset
set_option maxHeartbeats 2300000
variable {n r j k b : ℕ} {m : ℕ → ℕ}

def Small (n : ℕ) (m : ℕ → ℕ) := ∀ d, n+1<d → m d=0
def debit (m : ℕ → ℕ) (r b d : ℕ) := if r=d then m d-b else m d

def extract (n : ℕ) : List (ℕ × ℕ) → ℕ → (ℕ → ℕ) → ℕ
  | [], k, m => if k=0 ∧ (∑ d∈range (n+2), m d)=0 then 1 else 0
  | (r,j)::L, k, m =>
    ∑ b ∈ powers n j, if b*j≤k ∧ b≤m r then extract n L (k-b*j) (debit m r b) else 0

def signedAlgorithm (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :=
  extract n (factorList n) k m

def hookAlgorithm (n : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => signedAlgorithm n m 0
  | k+1 => signedAlgorithm n m (k+1) - hookAlgorithm n m k

theorem small_debit (h : Small n m) (r b : ℕ) : Small n (debit m r b) := by
  intro d hd
  simp [debit,h d hd]

theorem payment (h : b*j≤k ∧ b≤m r) :
    atom r j b + (k-b*j,debit m r b) = (k,m) := by
  apply Prod.ext
  · change b*j+(k-b*j)=k
    exact Nat.add_sub_of_le h.1
  funext d
  change (if r=d then b else 0)+debit m r b d = m d
  unfold debit
  split
  · subst d
    exact Nat.add_sub_of_le h.2
  exact zero_add _

theorem single_payment (S : Series) (r j b k : ℕ) (m : ℕ → ℕ) :
    (AddMonoidAlgebra.single (atom r j b) (1:ℕ) * S : Series) (k,m) =
    if b*j≤k ∧ b≤m r then S (k-b*j,debit m r b) else 0 := by
  split
  · rename_i h
    rw [AddMonoidAlgebra.single_mul_apply_aux S 1 _ _ (k-b*j,debit m r b),one_mul]
    intro x _
    exact ⟨fun e => add_left_cancel (e.trans (payment h).symm),
      fun e => by rw [e,payment h]⟩
  rename_i h
  apply AddMonoidAlgebra.single_mul_apply_of_not_exists_add
  rintro ⟨x,e⟩
  have a := congrArg Prod.fst e
  have c := congrArg (fun y : Profile => y.2 r) e
  change k=b*j+x.1 at a
  change m r=(if r=r then b else 0)+x.2 r at c
  rw [if_pos rfl] at c
  omega

theorem extract_correct (n : ℕ) (L : List (ℕ × ℕ)) (k : ℕ) (m : ℕ → ℕ) (h : Small n m) :
    extract n L k m = listProduct n L (k,m) := by
  classical
  induction L generalizing k m with
  | nil =>
    rw [extract,list_nil,AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply]
    have eq : (k=0 ∧ (∑ d∈range (n+2), m d)=0) ↔ (0:Profile)=(k,m) := by
      constructor
      · rintro ⟨a,v⟩
        apply Prod.ext a.symm
        funext d
        change 0=m d
        by_cases hd : n+1<d
        · exact (h _ hd).symm
        have l : m d ≤ ∑ i ∈ range (n+2), m i :=
          single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
        omega
      intro e
      exact ⟨(congrArg Prod.fst e).symm,sum_eq_zero (fun d _ =>
        (congrArg (fun y : Profile => y.2 d) e).symm)⟩
    simp only [eq]
  | cons p L ih =>
    obtain ⟨r,j⟩ := p
    rw [extract,list_cons,factor,sum_mul]
    symm
    refine (Finsupp.finset_sum_apply (powers n j)
      (fun b => AddMonoidAlgebra.single (atom r j b) 1 * listProduct n L) (k,m)).trans ?_
    apply sum_congr rfl
    intro b _
    rw [single_payment,ih _ _ (small_debit h r b)]

theorem signedAlgorithm_correct (part : Partition n m) (k : ℕ) :
    signedRow n m k = signedAlgorithm n m k := by
  rw [signedAlgorithm,extract_correct n _ _ _ part.2.1,list_grouped,signed_grouped part]

theorem hookAlgorithm_correct (part : Partition n m) (k : ℕ) :
    hookRow n m k = hookAlgorithm n m k := by
  induction k with
  | zero => rw [hookAlgorithm,←signedAlgorithm_correct part,signed_zero]
  | succ k ih =>
    have t := signed_succ n m k
    rw [signedAlgorithm_correct part,ih] at t
    have u:=(hook_bounds n m (k+1)).1
    rw [hookAlgorithm]
    omega

theorem problem_algorithm : Problem ↔
    ∀ n m, Partition n m → Band.Unimodal (fun k => (hookAlgorithm n m k : ℤ)) := by
  unfold Problem
  apply forall_congr'
  intro n
  apply forall_congr'
  intro m
  apply forall_congr'
  intro p
  rw [funext (hookAlgorithm_correct p)]

#print axioms single_payment
#print axioms extract_correct
#print axioms signedAlgorithm_correct
#print axioms hookAlgorithm_correct
#print axioms problem_algorithm
end Valley
