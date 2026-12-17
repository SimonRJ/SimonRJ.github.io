import GroupedAlgorithm

/-!
Per-rectangle reduction. Each pair in a label table is (degree, number of colors).
No zero-multiplicity lengths are traversed by the executable algorithm.
-/
namespace Valley.Rect
open Finset
set_option maxHeartbeats 2000000

def shape (r s d : ℕ) := if d = r then s else 0

def table (r : ℕ) := (List.range (r+1)).map fun j => (j,exponent r j)

def row : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], s, k => if k=0 ∧ s=0 then 1 else 0
  | (j,e)::L, s, k => ∑ b ∈ range (s+1),
      if b*j ≤ k then pick j e b * row L (s-b) (k-b*j) else 0

def active (r : ℕ) (L : List (ℕ × ℕ)) :=
  L.filterMap fun p => if p.1 = r then some (p.2,exponent r p.2) else none

theorem partition {r s n : ℕ} (hr : 0 < r) (hs : 0 < s) (hn : r*s = n+1) :
    Partition n (shape r s) := by
  have le : r ≤ n+1 := hn ▸ Nat.le_mul_of_pos_right r hs
  refine ⟨by simp [shape,hr.ne],fun d hd => by simp [shape,show d≠r by omega],?_⟩
  rw [sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · simp [shape,hn]
  intro d _ dr
  simp [shape,dr]

theorem active_degrees (n r : ℕ) :
    active r ((List.range n).flatMap fun i => (List.range (i+1)).map fun j => (i,j)) =
    if r<n then table r else [] := by
  induction n with
  | zero => simp [active]
  | succ n ih =>
    unfold active at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.filterMap_append,
      ih,List.filterMap_map]
    by_cases h : n=r
    · subst n
      simp [table,Function.comp_def]
    have t : (r<n+1) ↔ r<n := by omega
    simp [t,Function.comp_def,h]

theorem extract_rect (n r : ℕ) (le : r ≤ n+1) (L : List (ℕ × ℕ)) (s k : ℕ) :
    groupedExtract n L k (shape r s) = row (active r L) s k := by
  induction L generalizing k s with
  | nil =>
    have u : ∑ d ∈ range (n+2),shape r s d = s := by
      unfold shape
      rw [sum_ite_eq',if_pos (mem_range.mpr (by omega))]
    rw [groupedExtract,u]
    rfl
  | cons p L ih =>
    obtain ⟨i,j⟩ := p
    rw [groupedExtract,active,List.filterMap_cons]
    by_cases h : i=r
    · subst i
      simp only [if_pos rfl,shape]
      change (if s=0 then groupedExtract n L k (shape r s) else _) =
        row ((j,exponent r j)::active r L) s k
      rw [row]
      split
      · rename_i z
        simp [z,pick_zero,ih]
      apply sum_congr rfl
      intro b _
      have e : debit (shape r s) r b = shape r (s-b) := by
        funext d
        by_cases dr : d=r <;> simp [debit,shape,dr,Ne.symm]
      rw [e,ih]
      split
      · split
        · rename_i z
          rw [z,zero_mul]
        rfl
      rfl
    simp [shape,h,← show (fun d => if d=r then s else 0) = shape r s from rfl] at *
    exact ih s k

theorem row_signed {n r s : ℕ} (hr : 0<r) (hs : 0<s) (hn : r*s=n+1) (k : ℕ) :
    signedRow n (shape r s) k = row (table r) s k := by
  have le : r ≤ n+1 := hn ▸ Nat.le_mul_of_pos_right r hs
  rw [groupedRaw_correct (partition hr hs hn),groupedRaw,extract_rect n r le,degrees,
    active_degrees,if_pos (by omega)]

theorem row_bound {n r s : ℕ} (hr : 0<r) (hs : 0<s) (hn : r*s=n+1) (k : ℕ) :
    row (table r) s k < 2^(r*s+1) := by
  classical
  have h := row_signed hr hs hn k
  unfold signedRow at h
  have eq := Int.ofNat_inj.mp h
  rw [← eq,hn]
  apply lt_of_le_of_lt (card_filter_le _ _)
  have hle : powersetCard k (univ : Finset (Fin (n+1))) ⊆ univ.powerset :=
    fun _ a => mem_powerset.mpr (mem_powersetCard.mp a).1
  apply lt_of_le_of_lt (card_le_card hle)
  rw [card_powerset,card_univ,Fintype.card_fin,pow_succ]
  have : 0 < (2:ℕ)^(n+1) := by positivity
  omega

#print axioms row_signed
#print axioms row_bound
end Valley.Rect
