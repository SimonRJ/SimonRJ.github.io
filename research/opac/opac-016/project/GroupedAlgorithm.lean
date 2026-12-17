import BinomialFactor

/-! A shorter algorithm: one choice per distinct pair (length, degree).
The zero-multiplicity test skips every inactive cycle length. -/
namespace Valley
open Finset
set_option maxHeartbeats 1900000
variable {n r k : ℕ} {m : ℕ → ℕ}

def degrees (n : ℕ) := (List.range (n+2)).flatMap fun r =>
  (List.range (r+1)).map fun j => (r,j)

def groupedExtract (n : ℕ) : List (ℕ × ℕ) → ℕ → (ℕ → ℕ) → ℕ
  | [], k, m => if k=0 ∧ (∑ d∈range (n+2), m d)=0 then 1 else 0
  | (r,j)::L, k, m =>
    if m r=0 then groupedExtract n L k m else
    ∑ b ∈ range (m r+1), if b*j≤k then
      let c := pick j (exponent r j) b
      if c=0 then 0 else c * groupedExtract n L (k-b*j) (debit m r b)
    else 0

def groupedRaw (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :=
  groupedExtract n (degrees n) k m

def groupedHook (n : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => groupedRaw n m 0
  | k+1 => groupedRaw n m (k+1) - groupedHook n m k

noncomputable def chunk (n : ℕ) (p : ℕ × ℕ) := factor n p.1 p.2 ^ exponent p.1 p.2

noncomputable def chunks (n : ℕ) (L : List (ℕ × ℕ)) := (L.map (chunk n)).prod

theorem chunk_range (n t : ℕ) (g : ℕ → List (ℕ × ℕ)) :
    chunks n ((List.range t).flatMap g) =
      ∏ i ∈ range t, chunks n (g i) := by
  induction t with
  | zero => simp [chunks]
  | succ t ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,prod_range_succ,←ih]
    simp [chunks]

theorem chunk_row (n r t : ℕ) :
    chunks n ((List.range t).map (fun j => (r,j))) =
      ∏ j ∈ range t, factor n r j ^ labelNumber r j := by
  induction t with
  | zero => simp [chunks]
  | succ t ih =>
    rw [List.range_succ,List.map_append,prod_range_succ,←ih]
    simp [chunks,chunk,exponent_correct]

theorem chunk_series (n : ℕ) : chunks n (degrees n) = groupedProduct n := by
  rw [degrees,chunk_range,groupedProduct]
  exact prod_congr rfl (fun r _ => chunk_row n r _)

theorem partition_bound (p : Partition n m) (r : ℕ) : m r ≤ n+1 := by
  by_cases h : r=0
  · rw [h,p.1]
    omega
  by_cases lt : n+1<r
  · rw [p.2.1 _ lt]
    omega
  have a : r*m r ≤ ∑ d∈range (n+2), d*m d :=
    single_le_sum (f:=fun d => d*m d) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  rw [p.2.2] at a
  exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) a

theorem groupedExtract_correct (n : ℕ) (L : List (ℕ × ℕ)) (k : ℕ) (m : ℕ → ℕ)
    (h : Small n m) (bnd : ∀ d, m d ≤ n+1) :
    groupedExtract n L k m = chunks n L (k,m) := by
  induction L generalizing k m with
  | nil =>
    rw [groupedExtract]
    exact extract_correct n [] k m h
  | cons p L ih =>
    obtain ⟨r,j⟩ := p
    rw [groupedExtract]
    change _=evaluate n r j (exponent r j) (chunks n L) k m
    rw [binomial_factor _ _ _ _ _ _ _ (bnd _),weighted]
    split
    · rename_i e
      rw [e,sum_range_one,pick_zero,one_mul,pay_zero,ih k m h bnd]
    apply sum_congr rfl
    intro b hb
    have a : b≤m r := Nat.le_of_lt_succ (mem_range.mp hb)
    have v (d) : debit m r b d≤n+1 := by
      have t:=bnd d
      unfold debit
      split <;> omega
    rw [pay,ih _ _ (small_debit h r b) v]
    by_cases l : b*j≤k
    · simp only [if_pos l,if_pos (And.intro l a)]
      split
      · rename_i t
        rw [t,zero_mul]
      rfl
    simp [l]

theorem groupedRaw_correct (part : Partition n m) (k : ℕ) :
    signedRow n m k = groupedRaw n m k := by
  rw [groupedRaw,groupedExtract_correct _ _ _ _ part.2.1 (partition_bound part),
    chunk_series,signed_grouped part]

theorem groupedHook_correct (part : Partition n m) (k : ℕ) :
    hookRow n m k = groupedHook n m k := by
  induction k with
  | zero => rw [groupedHook,←groupedRaw_correct part,signed_zero]
  | succ k ih =>
    have t := signed_succ n m k
    rw [groupedRaw_correct part,ih] at t
    have u:=(hook_bounds n m (k+1)).1
    rw [groupedHook]
    omega

#print axioms groupedExtract_correct
#print axioms groupedRaw_correct
#print axioms groupedHook_correct
end Valley
