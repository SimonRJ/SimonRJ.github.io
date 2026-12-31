import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Other02.Defs
import Other02.Transfer

/-!
# From height functions to the transfer scheme

The sum of any function of `(numMin f, numMax f)` over all height functions on the
`(L + 2) × (k + 1)` grid equals the sum `total L k` of the transfer scheme.
-/

open Finset

namespace Miura8

/-- a vertical step as an integer -/
def vz (b : Bool) : ℤ := if b then 1 else -1

lemma lt_vz (x : ℤ) (b : Bool) : decide (x < x + vz b) = b := by cases b <;> simp [vz]

/-- left step at `i`, with prescribed step `a` into the first entry -/
def ls {k : ℕ} (a : Option Bool) (r : Fin (k + 1) → ℤ) (i : Fin (k + 1)) : Option Bool :=
  if h : i.val = 0 then a else some (decide (r ⟨i.val - 1, by omega⟩ < r i))

/-- right step at `i` -/
def rs {k : ℕ} (r : Fin (k + 1) → ℤ) (i : Fin (k + 1)) : Option Bool :=
  if h : i.val < k then some (decide (r i < r ⟨i.val + 1, by omega⟩)) else none

lemma ls_zero {k : ℕ} (a : Option Bool) (r : Fin (k + 1) → ℤ) : ls a r 0 = a := by simp [ls]
lemma ls_succ {k : ℕ} (a : Option Bool) (r : Fin (k + 2) → ℤ) (i : Fin (k + 1)) :
    ls a r i.succ = ls (some (decide (r 0 < r 1))) (Fin.tail r) i := by
  unfold ls
  rw [dif_neg (by simp)]
  split_ifs with h
  · have : i = 0 := Fin.ext h
    subst this; rfl
  · congr 2
    apply propext
    have : (⟨i.val, by omega⟩ : Fin (k + 2)) = Fin.succ ⟨i.val - 1, by omega⟩ := by
      ext; simp; omega
    simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.tail, this]
lemma rs_zero_zero (r : Fin 1 → ℤ) : rs r 0 = none := by simp [rs]
lemma rs_zero {k : ℕ} (r : Fin (k + 2) → ℤ) : rs r 0 = some (decide (r 0 < r 1)) := by
  simp [rs]
lemma rs_succ {k : ℕ} (r : Fin (k + 2) → ℤ) (i : Fin (k + 1)) :
    rs r i.succ = rs (Fin.tail r) i := by
  unfold rs
  by_cases h : i.val < k
  · rw [dif_pos (by simpa using h), dif_pos h]; rfl
  · rw [dif_neg (by simpa using h), dif_neg h]

/-- neighbouring entries differ by one -/
def RowOK {k : ℕ} (r : Fin (k + 1) → ℤ) : Prop :=
  ∀ i : Fin k, r i.succ - r i.castSucc = 1 ∨ r i.succ - r i.castSucc = -1

lemma rowOK_zero (r : Fin 1 → ℤ) : RowOK r := fun i => i.elim0
lemma rowOK_succ {k : ℕ} (r : Fin (k + 2) → ℤ) :
    RowOK r ↔ (r 1 - r 0 = 1 ∨ r 1 - r 0 = -1) ∧ RowOK (Fin.tail r) := by
  unfold RowOK
  rw [Fin.forall_fin_succ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => by have := h2 i; simpa [Fin.tail] using this⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i => by have := h2 i; simpa [Fin.tail] using this⟩

/-- add a row of vertical steps -/
def addv {k : ℕ} (r : Fin (k + 1) → ℤ) (w : Fin (k + 1) → Bool) : Fin (k + 1) → ℤ :=
  fun j => r j + vz (w j)
/-- subtract a row of vertical steps -/
def subv {k : ℕ} (r : Fin (k + 1) → ℤ) (w : Fin (k + 1) → Bool) : Fin (k + 1) → ℤ :=
  fun j => r j - vz (w j)

lemma subv_addv {k : ℕ} (r : Fin (k + 1) → ℤ) (w : Fin (k + 1) → Bool) : subv (addv r w) w = r := by
  funext j; simp [subv, addv]

/-- the moves of a row `r` entered by the vertical steps `v` -/
def mvs : {k : ℕ} → (Fin (k + 1) → ℤ) → (Fin (k + 1) → Bool) → List Mv
  | 0, _, _ => []
  | _ + 1, r, v => (if v 0 = v 1 then Mv.st (decide (r 0 < r 1)) else Mv.fl) ::
      mvs (Fin.tail r) (Fin.tail v)

/-- a sum over the cells of a row -/
def rowSum {k : ℕ} (g : Option Bool → Option Bool → Bool → Bool → ℕ) (l : Option Bool)
    (r : Fin (k + 1) → ℤ) (v w : Fin (k + 1) → Bool) : ℕ :=
  ∑ j, g (ls l r j) (rs r j) (v j) (w j)

lemma rowSum_zero (g : Option Bool → Option Bool → Bool → Bool → ℕ) (l : Option Bool)
    (r : Fin 1 → ℤ) (v w : Fin 1 → Bool) : rowSum g l r v w = g l none (v 0) (w 0) := by
  simp [rowSum, ls_zero, rs_zero_zero]

lemma rowSum_succ {k : ℕ} (g : Option Bool → Option Bool → Bool → Bool → ℕ) (l : Option Bool)
    (r : Fin (k + 2) → ℤ) (v w : Fin (k + 2) → Bool) : rowSum g l r v w =
      g l (some (decide (r 0 < r 1))) (v 0) (w 0) +
        rowSum g (some (decide (r 0 < r 1))) (Fin.tail r) (Fin.tail v) (Fin.tail w) := by
  unfold rowSum
  rw [Fin.sum_univ_succ, ls_zero, rs_zero]
  simp only [ls_succ, rs_succ]; rfl

/-- completed minima of a middle row -/
def gmin (l r : Option Bool) (v w : Bool) : ℕ := (!v && w && hmn l r).toNat
/-- completed maxima of a middle row -/
def gmax (l r : Option Bool) (v w : Bool) : ℕ := (v && !w && hmx l r).toNat

lemma sum_bool_fun {k : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (k + 1) → Bool) → M) :
    ∑ w, F w = ∑ b : Bool, ∑ w : Fin k → Bool, F (Fin.cons b w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun _ => rfl).symm

lemma mvx_aux (p q : Bool) (x y : ℤ) (a : y - x = 1 ∨ y - x = -1)
    (b : y - vz q - (x - vz p) = 1 ∨ y - vz q - (x - vz p) = -1) :
    (if p = q then Mv.st (decide (x < y)) else Mv.fl).x p = decide (x < y) ∧
    (if p = q then Mv.st (decide (x < y)) else Mv.fl).vn p = q ∧
    (if p = q then Mv.st (decide (x < y)) else Mv.fl).px p = decide (x - vz p < y - vz q) := by
  cases p <;> cases q <;> simp only [vz] at b ⊢ <;> rcases a with a | a
  all_goals
    first
    | (exfalso; simp at b; omega)
    | (have h5 : x < y := by omega
       simp [h5, Mv.st, Mv.x, Mv.vn, Mv.px]; done)
    | (have h5 : ¬ x < y := by omega
       simp [h5, Mv.st, Mv.x, Mv.vn, Mv.px]; done)
    | (have h5 : x < y := by omega
       simp [h5, Mv.st, Mv.x, Mv.vn, Mv.px]; omega)
    | (have h5 : ¬ x < y := by omega
       simp [h5, Mv.st, Mv.x, Mv.vn, Mv.px]; omega)

lemma mvx {k : ℕ} (r : Fin (k + 2) → ℤ) (v : Fin (k + 2) → Bool) (h1 : RowOK r)
    (h2 : RowOK (subv r v)) :
    (if v 0 = v 1 then Mv.st (decide (r 0 < r 1)) else Mv.fl).x (v 0) = decide (r 0 < r 1) ∧
    (if v 0 = v 1 then Mv.st (decide (r 0 < r 1)) else Mv.fl).vn (v 0) = v 1 ∧
    (if v 0 = v 1 then Mv.st (decide (r 0 < r 1)) else Mv.fl).px (v 0) =
      decide (subv r v 0 < subv r v 1) :=
  mvx_aux _ _ _ _ ((rowOK_succ r).1 h1).1 ((rowOK_succ _).1 h2).1

/-- One added row: the transfer list describes all choices of the next vertical steps. -/
lemma tr_sum : ∀ {k : ℕ} (r : Fin (k + 1) → ℤ) (v : Fin (k + 1) → Bool) (l : Option Bool) (b : Bool)
    (f : ℕ → ℕ → List Mv → ℕ), RowOK r → RowOK (subv r v) →
    ∑ w : Fin k → Bool, (open Classical in if RowOK (addv r (Fin.cons b w)) then
      f (rowSum gmin l r v (Fin.cons b w)) (rowSum gmax l r v (Fin.cons b w))
        (mvs (addv r (Fin.cons b w)) (Fin.cons b w)) else 0) =
    ((tr (v 0) l b (mvs r v)).map fun e => f e.1 e.2.1 e.2.2).sum := by
  intro k
  induction k with
  | zero =>
    intro r v l b f _ _
    simp [rowOK_zero, rowSum_zero, mvs, tr, gmin, gmax]
  | succ k ih =>
    intro r v l b f h1 h2
    obtain ⟨m1, m2, -⟩ := mvx r v h1 h2
    have a := ((rowOK_succ r).1 h1).1
    have h1' := ((rowOK_succ r).1 h1).2
    have h2' : RowOK (subv (Fin.tail r) (Fin.tail v)) := ((rowOK_succ _).1 h2).2
    rw [mvs, tr, m1, m2, sum_bool_fun]
    rw [List.map_append, List.sum_append, List.map_map]
    have tailc : ∀ (b' : Bool) (w : Fin k → Bool),
        Fin.tail (addv r (Fin.cons b (Fin.cons b' w))) = addv (Fin.tail r) (Fin.cons b' w) :=
      fun b' w => rfl
    have h0 : ∀ (b' : Bool) (w : Fin k → Bool), addv r (Fin.cons b (Fin.cons b' w)) 0 = r 0 + vz b :=
      fun b' w => rfl
    have h01 : ∀ (b' : Bool) (w : Fin k → Bool), addv r (Fin.cons b (Fin.cons b' w)) 1 = r 1 + vz b' :=
      fun b' w => rfl
    -- the contribution of the next vertical step `b'`
    have key : ∀ b' : Bool, (r 1 + vz b' - (r 0 + vz b) = 1 ∨ r 1 + vz b' - (r 0 + vz b) = -1) →
        ∑ w : Fin k → Bool, (open Classical in if RowOK (addv r (Fin.cons b (Fin.cons b' w))) then
          f (rowSum gmin l r v (Fin.cons b (Fin.cons b' w)))
            (rowSum gmax l r v (Fin.cons b (Fin.cons b' w)))
            (mvs (addv r (Fin.cons b (Fin.cons b' w))) (Fin.cons b (Fin.cons b' w))) else 0) =
        ((tr (v 1) (some (decide (r 0 < r 1))) b' (mvs (Fin.tail r) (Fin.tail v))).map fun e =>
          f (gmin l (some (decide (r 0 < r 1))) (v 0) b + e.1)
            (gmax l (some (decide (r 0 < r 1))) (v 0) b + e.2.1)
            ((if b = b' then Mv.st (decide (r 0 + vz b < r 1 + vz b')) else Mv.fl) :: e.2.2)).sum := by
      intro b' hb'
      refine Eq.trans ?_ (ih (Fin.tail r) (Fin.tail v) (some (decide (r 0 < r 1))) b' (fun i j t =>
          f (gmin l (some (decide (r 0 < r 1))) (v 0) b + i)
            (gmax l (some (decide (r 0 < r 1))) (v 0) b + j)
            ((if b = b' then Mv.st (decide (r 0 + vz b < r 1 + vz b')) else Mv.fl) :: t)) h1' h2')
      apply sum_congr rfl; intro w _
      have : RowOK (addv r (Fin.cons b (Fin.cons b' w))) ↔
          RowOK (addv (Fin.tail r) (Fin.cons b' w)) := by
        rw [rowOK_succ, tailc, h0, h01]; exact and_iff_right hb'
      by_cases h : RowOK (addv r (Fin.cons b (Fin.cons b' w)))
      · rw [if_pos h, if_pos (this.1 h), rowSum_succ, rowSum_succ]; rfl
      · rw [if_neg h, if_neg fun h' => h (this.2 h')]
    have key0 : ∀ b' : Bool, ¬ (r 1 + vz b' - (r 0 + vz b) = 1 ∨ r 1 + vz b' - (r 0 + vz b) = -1) →
        ∑ w : Fin k → Bool, (open Classical in if RowOK (addv r (Fin.cons b (Fin.cons b' w))) then
          f (rowSum gmin l r v (Fin.cons b (Fin.cons b' w)))
            (rowSum gmax l r v (Fin.cons b (Fin.cons b' w)))
            (mvs (addv r (Fin.cons b (Fin.cons b' w))) (Fin.cons b (Fin.cons b' w))) else 0) = 0 := by
      intro b' hb'
      apply sum_eq_zero; intro w _
      rw [if_neg]
      rw [rowOK_succ, h0, h01]; exact fun h => hb' h.1
    have hsame := key b (by rcases a with a | a <;> [left; right] <;> linarith)
    have hsum : ∀ F : Bool → ℕ, ∑ b' : Bool, F b' = F b + F (!b) := by
      intro F; cases b <;> simp [Fintype.sum_bool, add_comm]
    rw [hsum, hsame]
    congr 1
    · congr 1; apply List.map_congr_left; intro e _
      simp [Function.comp, gmin, gmax]
    · by_cases hx : b = decide (r 0 < r 1)
      · rw [if_pos hx, key (!b)]
        · rw [List.map_map]; congr 1; apply List.map_congr_left; intro e _
          have : ¬ b = !b := by cases b <;> decide
          simp [Function.comp, gmin, gmax]
        · cases b <;> simp at hx <;> simp [vz] <;> omega
      · rw [if_neg hx, key0 (!b)]
        · simp
        · cases b <;> simp at hx <;> simp [vz] <;> omega

/-! ### The first row -/

open Classical in
/-- All rows starting at `c`. -/
noncomputable def rows : (k : ℕ) → ℤ → Finset (Fin (k + 1) → ℤ)
  | 0, c => {fun _ => c}
  | k + 1, c => univ.biUnion fun x : Bool => (rows k (c + vz x)).image fun r => Fin.cons c r

lemma mem_rows : ∀ {k : ℕ} {c : ℤ} {r : Fin (k + 1) → ℤ}, r ∈ rows k c ↔ r 0 = c ∧ RowOK r
  | 0, c, r => by
    simp only [rows, mem_singleton, rowOK_zero, and_true]
    constructor
    · rintro rfl; rfl
    · intro h; funext i; obtain rfl : i = 0 := Fin.ext (by omega)
      exact h
  | k + 1, c, r => by
    simp only [rows, mem_biUnion, mem_univ, true_and, mem_image, mem_rows, rowOK_succ]
    constructor
    · rintro ⟨x, r, ⟨h1, h2⟩, rfl⟩
      refine ⟨rfl, ?_, h2⟩
      have : (Fin.cons c r : Fin (k + 2) → ℤ) 1 = r 0 := rfl
      rw [this, h1]; cases x <;> simp [vz]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨decide (r 1 - r 0 = 1), Fin.tail r, ⟨?_, h3⟩, ?_⟩
      · have : Fin.tail r 0 = r 1 := rfl
        rw [this, ← h1]; rcases h2 with h2 | h2 <;> simp [h2, vz] <;> omega
      · rw [← h1]; exact Fin.cons_self_tail r

lemma sum_rows_succ {k : ℕ} (c : ℤ) (F : (Fin (k + 2) → ℤ) → ℕ) :
    ∑ r ∈ rows (k + 1) c, F r = ∑ x : Bool, ∑ r ∈ rows k (c + vz x), F (Fin.cons c r) := by
  classical
  rw [rows, sum_biUnion]
  · apply sum_congr rfl; intro x _
    rw [sum_image]
    intro a _ b _ h; exact Fin.cons_right_injective _ h
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
    obtain ⟨b, hb, h⟩ := mem_image.1 hr'
    obtain rfl := Fin.cons_right_injective _ h
    have h1 := (mem_rows.1 ha).1; have h2 := (mem_rows.1 hb).1
    apply hxy; rw [h1] at h2
    cases x <;> cases y <;> simp [vz] at h2 ⊢

/-- minima of a first row -/
def gfmin (l r : Option Bool) (_ w : Bool) : ℕ := (w && hmn l r).toNat
/-- maxima of a first row -/
def gfmax (l r : Option Bool) (_ w : Bool) : ℕ := (!w && hmx l r).toNat

/-- The first two rows are listed by `allM`. -/
lemma first_sum : ∀ (k : ℕ) (c : ℤ) (l : Option Bool) (b : Bool) (f : ℕ → ℕ → List Mv → ℕ)
    (v : Fin (k + 1) → Bool),
    ∑ r ∈ rows k c, ∑ w : Fin k → Bool, (open Classical in if RowOK (addv r (Fin.cons b w)) then
      f (rowSum gfmin l r v (Fin.cons b w)) (rowSum gfmax l r v (Fin.cons b w))
        (mvs (addv r (Fin.cons b w)) (Fin.cons b w)) else 0) =
    ((allM k).map fun t => f (fmin b l t) (fmax b l t) t).sum := by
  intro k
  induction k with
  | zero =>
    intro c l b f v
    simp [rows, rowOK_zero, rowSum_zero, mvs, allM, gfmin, gfmax, fmin, fmax]
  | succ k ih =>
    intro c l b f v
    rw [sum_rows_succ]
    have key : ∀ x b' : Bool, (vz x + vz b' - vz b = 1 ∨ vz x + vz b' - vz b = -1) →
        ∑ r ∈ rows k (c + vz x), ∑ w : Fin k → Bool,
          (open Classical in if RowOK (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w))) then
          f (rowSum gfmin l (Fin.cons c r : Fin (k + 2) → ℤ) v (Fin.cons b (Fin.cons b' w)))
            (rowSum gfmax l (Fin.cons c r : Fin (k + 2) → ℤ) v (Fin.cons b (Fin.cons b' w)))
            (mvs (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w)))
              (Fin.cons b (Fin.cons b' w))) else 0) =
        ((allM k).map fun t => f (gfmin l (some x) b b + fmin b' (some x) t)
          (gfmax l (some x) b b + fmax b' (some x) t)
          ((if b = b' then Mv.st (decide (vz b < vz x + vz b')) else Mv.fl) :: t)).sum := by
      intro x b' hb'
      rw [← ih (c + vz x) (some x) b' (fun i j t => f (gfmin l (some x) b b + i)
          (gfmax l (some x) b b + j)
          ((if b = b' then Mv.st (decide (vz b < vz x + vz b')) else Mv.fl) :: t)) (Fin.tail v)]
      apply sum_congr rfl; intro r hr; apply sum_congr rfl; intro w _
      have hr0 := (mem_rows.1 hr).1
      have e0 : addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w)) 0 = c + vz b := rfl
      have e1 : addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w)) 1 =
          c + vz x + vz b' := by rw [← hr0]; rfl
      have et : Fin.tail (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w))) =
          addv r (Fin.cons b' w) := rfl
      have hx : decide ((Fin.cons c r : Fin (k + 2) → ℤ) 0 < (Fin.cons c r : Fin (k + 2) → ℤ) 1) = x := by
        have : (Fin.cons c r : Fin (k + 2) → ℤ) 1 = c + vz x := hr0
        rw [this, Fin.cons_zero]; cases x <;> simp [vz]
      have hiff : RowOK (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w))) ↔
          RowOK (addv r (Fin.cons b' w)) := by
        rw [rowOK_succ, et, e0, e1]; apply and_iff_right
        rcases hb' with h | h <;> [left; right] <;> linarith
      by_cases h : RowOK (addv r (Fin.cons b' w))
      · rw [if_pos h, if_pos (hiff.2 h), rowSum_succ, rowSum_succ, mvs, et, e0, e1, hx]
        have hd : decide (c + vz b < c + vz x + vz b') = decide (vz b < vz x + vz b') := by
          congr 1; apply propext; constructor <;> intro h <;> linarith
        rw [hd]; rfl
      · rw [if_neg h, if_neg fun h' => h (hiff.1 h')]
    have key0 : ∀ x b' : Bool, ¬ (vz x + vz b' - vz b = 1 ∨ vz x + vz b' - vz b = -1) →
        ∑ r ∈ rows k (c + vz x), ∑ w : Fin k → Bool,
          (open Classical in if RowOK (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w))) then
          f (rowSum gfmin l (Fin.cons c r : Fin (k + 2) → ℤ) v (Fin.cons b (Fin.cons b' w)))
            (rowSum gfmax l (Fin.cons c r : Fin (k + 2) → ℤ) v (Fin.cons b (Fin.cons b' w)))
            (mvs (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w)))
              (Fin.cons b (Fin.cons b' w))) else 0) = 0 := by
      intro x b' hb'
      apply sum_eq_zero; intro r hr; apply sum_eq_zero; intro w _
      have hr0 := (mem_rows.1 hr).1
      rw [if_neg]
      intro h
      have h := ((rowOK_succ _).1 h).1
      have e0 : addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w)) 0 = c + vz b := rfl
      have e1 : addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w)) 1 =
          c + vz x + vz b' := by rw [← hr0]; rfl
      rw [e0, e1] at h
      apply hb'; rcases h with h | h <;> [left; right] <;> linarith
    have split : ∀ x : Bool, ∑ r ∈ rows k (c + vz x), ∑ w : Fin (k + 1) → Bool,
          (open Classical in if RowOK (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b w)) then
          f (rowSum gfmin l (Fin.cons c r : Fin (k + 2) → ℤ) v (Fin.cons b w))
            (rowSum gfmax l (Fin.cons c r : Fin (k + 2) → ℤ) v (Fin.cons b w))
            (mvs (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b w)) (Fin.cons b w)) else 0) =
        ∑ b' : Bool, ∑ r ∈ rows k (c + vz x), ∑ w : Fin k → Bool,
          (open Classical in if RowOK (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w))) then
          f (rowSum gfmin l (Fin.cons c r : Fin (k + 2) → ℤ) v (Fin.cons b (Fin.cons b' w)))
            (rowSum gfmax l (Fin.cons c r : Fin (k + 2) → ℤ) v (Fin.cons b (Fin.cons b' w)))
            (mvs (addv (Fin.cons c r : Fin (k + 2) → ℤ) (Fin.cons b (Fin.cons b' w)))
              (Fin.cons b (Fin.cons b' w))) else 0) := by
      intro x
      symm; rw [sum_comm]
      apply sum_congr rfl; intro r _
      rw [sum_bool_fun (k := k)]
    rw [sum_congr rfl fun x _ => split x]
    simp only [Fintype.sum_bool, allM, List.map_append, List.sum_append, List.map_map]
    cases b
    · rw [key0 true true (by simp [vz]), key true false (by simp [vz]), key false true (by simp [vz]),
        key false false (by simp [vz])]
      simp only [Function.comp_def, fmin, fmax, Mv.vn, Mv.px, Mv.st, vz, gfmin, gfmax]
      simp; ring
    · rw [key true true (by simp [vz]), key true false (by simp [vz]), key false true (by simp [vz]),
        key0 false false (by simp [vz])]
      simp only [Function.comp_def, fmin, fmax, Mv.vn, Mv.px, Mv.st, vz, gfmin, gfmax]
      simp; ring

/-! ### Grids -/

section grids
variable {k : ℕ}

open Classical in
/-- All ways to continue the row `r` by `L` further rows. -/
noncomputable def exts : (L : ℕ) → (Fin (k + 1) → ℤ) → Finset (Fin (L + 1) → Fin (k + 1) → ℤ)
  | 0, r => {fun _ => r}
  | L + 1, r => univ.biUnion fun w : Fin (k + 1) → Bool => if RowOK (addv r w) then
      (exts L (addv r w)).image fun g => Fin.cons r g else ∅

lemma addv_injective (r : Fin (k + 1) → ℤ) : Function.Injective (addv r) := by
  intro w w' h; funext j
  have := congrFun h j
  simp only [addv] at this
  cases h1 : w j <;> cases h2 : w' j <;> simp [h1, h2, vz] at this ⊢

lemma exts_zero : ∀ {L : ℕ} {r : Fin (k + 1) → ℤ} {g}, g ∈ exts L r → g 0 = r
  | 0, r, g, h => by rw [exts, mem_singleton] at h; subst h; rfl
  | L + 1, r, g, h => by
    simp only [exts, mem_biUnion, mem_univ, true_and] at h
    obtain ⟨w, h⟩ := h
    split_ifs at h
    · obtain ⟨g, -, rfl⟩ := mem_image.1 h; rfl
    · simp at h

lemma mem_exts : ∀ {L : ℕ} {r : Fin (k + 1) → ℤ} {g : Fin (L + 1) → Fin (k + 1) → ℤ}, RowOK r →
    (g ∈ exts L r ↔ g 0 = r ∧ (∀ i, RowOK (g i)) ∧
      ∀ (i : Fin L) j, g i.succ j - g i.castSucc j = 1 ∨ g i.succ j - g i.castSucc j = -1)
  | 0, r, g, hr => by
    rw [exts, mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ => hr, fun i => i.elim0⟩
    · rintro ⟨h, -⟩; funext i; obtain rfl : i = 0 := Fin.ext (by omega)
      exact h
  | L + 1, r, g, hr => by
    simp only [exts, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨w, h⟩
      split_ifs at h with hw
      · obtain ⟨g, hg, rfl⟩ := mem_image.1 h
        obtain ⟨h1, h2, h3⟩ := (mem_exts hw).1 hg
        refine ⟨rfl, ?_, ?_⟩
        · intro i; refine Fin.cases hr (fun i => ?_) i; exact h2 i
        · intro i j
          refine Fin.cases ?_ (fun i => ?_) i
          · change g 0 j - r j = 1 ∨ g 0 j - r j = -1
            rw [h1]; simp only [addv]; cases w j <;> simp [vz]
          · exact h3 i j
      · simp at h
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun j => decide (g 1 j - g 0 j = 1), ?_⟩
      have hg1 : addv r (fun j => decide (g 1 j - g 0 j = 1)) = g 1 := by
        funext j
        have := h3 0 j
        change g 1 j - g 0 j = 1 ∨ g 1 j - g 0 j = -1 at this
        rw [← h1]; simp only [addv, vz]
        rcases this with h | h <;> simp [h] <;> omega
      have hw : RowOK (addv r fun j => decide (g 1 j - g 0 j = 1)) := by rw [hg1]; exact h2 1
      rw [if_pos hw]
      refine mem_image.2 ⟨Fin.tail g, (mem_exts hw).2 ⟨hg1.symm, fun i => h2 i.succ, fun i j => ?_⟩, ?_⟩
      · exact h3 i.succ j
      · rw [← h1]; exact Fin.cons_self_tail g

lemma sum_exts_succ {L : ℕ} (r : Fin (k + 1) → ℤ)
    (F : (Fin (L + 2) → Fin (k + 1) → ℤ) → ℕ) :
    ∑ g ∈ exts (L + 1) r, F g = ∑ w : Fin (k + 1) → Bool, (open Classical in
      if RowOK (addv r w) then ∑ g ∈ exts L (addv r w), F (Fin.cons r g) else 0) := by
  classical
  rw [exts, sum_biUnion]
  · apply sum_congr rfl; intro w _
    split_ifs
    · rw [sum_image]
      intro a _ b _ h; exact Fin.cons_right_injective _ h
    · simp
  · intro w _ w' _ hww'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg hg'
    split_ifs at hg hg'
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hg
      obtain ⟨b, hb, h⟩ := mem_image.1 hg'
      obtain rfl := Fin.cons_right_injective _ h
      exact hww' (addv_injective r ((exts_zero ha).symm.trans (exts_zero hb)))
    all_goals simp at hg hg'

/-- strict minima of a grid, with prescribed vertical steps `a` into the first row -/
def MN {L : ℕ} (a : Fin (k + 1) → Option Bool) (g : Fin (L + 1) → Fin (k + 1) → ℤ) : ℕ :=
  ∑ i, ∑ j, (hmn (ls none (g i) j) (rs (g i) j) &&
    hmn (ls (a j) (fun i => g i j) i) (rs (fun i => g i j) i)).toNat
/-- strict maxima of a grid, with prescribed vertical steps `a` into the first row -/
def MX {L : ℕ} (a : Fin (k + 1) → Option Bool) (g : Fin (L + 1) → Fin (k + 1) → ℤ) : ℕ :=
  ∑ i, ∑ j, (hmx (ls none (g i) j) (rs (g i) j) &&
    hmx (ls (a j) (fun i => g i j) i) (rs (fun i => g i j) i)).toNat

lemma MN_cons {L : ℕ} (a : Fin (k + 1) → Option Bool) (r : Fin (k + 1) → ℤ) (w : Fin (k + 1) → Bool)
    (g : Fin (L + 1) → Fin (k + 1) → ℤ) (hg : g 0 = addv r w) :
    MN a (Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) =
      (∑ j, (hmn (ls none r j) (rs r j) && hmn (a j) (some (w j))).toNat) +
        MN (fun j => some (w j)) g := by
  unfold MN
  rw [Fin.sum_univ_succ]
  have hd : ∀ j, decide (r j < g 0 j) = w j := by
    intro j; rw [hg]; exact lt_vz _ _
  congr 1
  · apply sum_congr rfl; intro j _
    rw [ls_zero, rs_zero]
    have : decide ((Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) 0 j <
      (Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) 1 j) = w j := hd j
    rw [this]; rfl
  · apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [ls_succ, rs_succ]
    have : decide ((Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) 0 j <
      (Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) 1 j) = w j := hd j
    rw [this]; rfl

lemma MX_cons {L : ℕ} (a : Fin (k + 1) → Option Bool) (r : Fin (k + 1) → ℤ) (w : Fin (k + 1) → Bool)
    (g : Fin (L + 1) → Fin (k + 1) → ℤ) (hg : g 0 = addv r w) :
    MX a (Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) =
      (∑ j, (hmx (ls none r j) (rs r j) && hmx (a j) (some (w j))).toNat) +
        MX (fun j => some (w j)) g := by
  unfold MX
  rw [Fin.sum_univ_succ]
  have hd : ∀ j, decide (r j < g 0 j) = w j := by
    intro j; rw [hg]; exact lt_vz _ _
  congr 1
  · apply sum_congr rfl; intro j _
    rw [ls_zero, rs_zero]
    have : decide ((Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) 0 j <
      (Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) 1 j) = w j := hd j
    rw [this]; rfl
  · apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [ls_succ, rs_succ]
    have : decide ((Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) 0 j <
      (Fin.cons r g : Fin (L + 2) → Fin (k + 1) → ℤ) 1 j) = w j := hd j
    rw [this]; rfl

lemma lmin_eq : ∀ {k : ℕ} (r : Fin (k + 1) → ℤ) (v : Fin (k + 1) → Bool) (l : Option Bool), RowOK r →
    RowOK (subv r v) → lmin (v 0) l (mvs r v) =
      rowSum (fun l r v _ => (!v && hmn l r).toNat) l r v v ∧
    lmax (v 0) l (mvs r v) = rowSum (fun l r v _ => (v && hmx l r).toNat) l r v v := by
  intro k
  induction k with
  | zero => intro r v l _ _; simp [mvs, lmin, lmax, rowSum_zero]
  | succ k ih =>
    intro r v l h1 h2
    obtain ⟨m1, m2, -⟩ := mvx r v h1 h2
    have := ih (Fin.tail r) (Fin.tail v) (some (decide (r 0 < r 1))) ((rowOK_succ r).1 h1).2
      ((rowOK_succ _).1 h2).2
    rw [mvs, lmin, lmax, m1, m2, rowSum_succ, rowSum_succ, ← this.1, ← this.2]
    exact ⟨rfl, rfl⟩

lemma sum_vfun (F : (Fin (k + 1) → Bool) → ℕ) : ∑ w, F w =
    ∑ w : Fin k → Bool, F (Fin.cons true w) + ∑ w : Fin k → Bool, F (Fin.cons false w) := by
  rw [sum_bool_fun]; simp

/-- Continuing a row by `L` rows is described by `gen`. -/
lemma exts_sum : ∀ (L : ℕ) (r : Fin (k + 1) → ℤ) (v : Fin (k + 1) → Bool) (φ : ℕ → ℕ → ℕ), RowOK r →
    RowOK (subv r v) → ∑ g ∈ exts L r, φ (MN (fun j => some (v j)) g) (MX (fun j => some (v j)) g) =
      gen L (v 0, mvs r v) φ := by
  intro L
  induction L with
  | zero =>
    intro r v φ h1 h2
    obtain ⟨e1, e2⟩ := lmin_eq r v none h1 h2
    rw [exts, sum_singleton, gen, e1, e2]
    congr 1
    · rw [MN, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, rowSum]
      apply sum_congr rfl; intro j _
      rw [ls_zero, rs_zero_zero]; cases v j <;> simp
    · rw [MX, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, rowSum]
      apply sum_congr rfl; intro j _
      rw [ls_zero, rs_zero_zero]; cases v j <;> simp
  | succ L ih =>
    intro r v φ h1 h2
    rw [sum_exts_succ, gen, trans, List.map_append, List.sum_append, List.map_map, List.map_map]
    have step : ∀ w : Fin (k + 1) → Bool, (open Classical in if RowOK (addv r w) then
        ∑ g ∈ exts L (addv r w), φ (MN (fun j => some (v j)) (Fin.cons r g : Fin (L + 2) → _))
          (MX (fun j => some (v j)) (Fin.cons r g : Fin (L + 2) → _)) else 0) =
        (open Classical in if RowOK (addv r w) then gen L (w 0, mvs (addv r w) w)
          (fun a b => φ (rowSum gmin none r v w + a) (rowSum gmax none r v w + b)) else 0) := by
      intro w
      by_cases hw : RowOK (addv r w)
      · rw [if_pos hw, if_pos hw, ← ih (addv r w) w _ hw (by rw [subv_addv]; exact h1)]
        apply sum_congr rfl; intro g hg
        rw [MN_cons _ _ w g (exts_zero hg), MX_cons _ _ w g (exts_zero hg)]
        congr 2
        · apply sum_congr rfl; intro j _
          cases v j <;> cases w j <;> simp [gmin]
        · apply sum_congr rfl; intro j _
          cases v j <;> cases w j <;> simp [gmax]
      · rw [if_neg hw, if_neg hw]
    rw [sum_congr rfl fun w _ => step w, sum_vfun]
    have t1 := tr_sum r v none true (fun i j t => gen L (true, t) fun a b => φ (i + a) (j + b)) h1 h2
    have t2 := tr_sum r v none false (fun i j t => gen L (false, t) fun a b => φ (i + a) (j + b)) h1 h2
    exact congrArg₂ (· + ·) t1 t2

/-- All grids with `L + 2` rows, normalised at the corner. -/
lemma grids_sum (L k : ℕ) (φ : ℕ → ℕ → ℕ) :
    ∑ r ∈ rows k 0, ∑ g ∈ exts (L + 1) r, φ (MN (fun _ => none) g) (MX (fun _ => none) g) =
      total L k φ := by
  have step : ∀ r ∈ rows k 0, ∑ g ∈ exts (L + 1) r, φ (MN (fun _ => none) g) (MX (fun _ => none) g) =
      ∑ w : Fin (k + 1) → Bool, (open Classical in if RowOK (addv r w) then
        gen L (w 0, mvs (addv r w) w)
          (fun a b => φ (rowSum gfmin none r w w + a) (rowSum gfmax none r w w + b)) else 0) := by
    intro r hr
    have h1 := (mem_rows.1 hr).2
    rw [sum_exts_succ]
    apply sum_congr rfl; intro w _
    by_cases hw : RowOK (addv r w)
    · rw [if_pos hw, if_pos hw, ← exts_sum L (addv r w) w _ hw (by rw [subv_addv]; exact h1)]
      apply sum_congr rfl; intro g hg
      rw [MN_cons _ _ w g (exts_zero hg), MX_cons _ _ w g (exts_zero hg)]
      congr 2
      · apply sum_congr rfl; intro j _
        cases w j <;> simp [gfmin]
      · apply sum_congr rfl; intro j _
        cases w j <;> simp [gfmax]
    · rw [if_neg hw, if_neg hw]
  rw [sum_congr rfl step, sum_congr rfl fun r _ => sum_vfun _, sum_add_distrib, total, allS,
    List.map_append, List.sum_append, List.map_map, List.map_map]
  have t1 := first_sum k 0 none true (fun i j t => gen L (true, t) fun a b => φ (i + a) (j + b))
    (fun _ => true)
  have t2 := first_sum k 0 none false (fun i j t => gen L (false, t) fun a b => φ (i + a) (j + b))
    (fun _ => true)
  exact congrArg₂ (· + ·) t1 t2

end grids

/-! ### Height functions -/

section link
variable {L k : ℕ}

lemma hmn_iff (l r : Option Bool) : hmn l r = true ↔ l ≠ some true ∧ r ≠ some false := by
  rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> simp

lemma hmx_iff (l r : Option Bool) : hmx l r = true ↔ l ≠ some false ∧ r ≠ some true := by
  rcases l with _ | _ | _ <;> rcases r with _ | _ | _ <;> simp

/-- one-dimensional strict minimum -/
lemma hmn_line {k : ℕ} (r : Fin (k + 1) → ℤ) (h : RowOK r) (j : Fin (k + 1)) :
    hmn (ls none r j) (rs r j) = true ↔
      ∀ j' : Fin (k + 1), (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) → r j < r j' := by
  have hne : ∀ a b : Fin (k + 1), a.val + 1 = b.val → r b - r a = 1 ∨ r b - r a = -1 := by
    intro a b hab
    have := h ⟨a.val, by omega⟩
    have e1 : (⟨a.val, by omega⟩ : Fin k).succ = b := by ext; simpa using hab
    have e2 : (⟨a.val, by omega⟩ : Fin k).castSucc = a := by ext; simp
    rwa [e1, e2] at this
  rw [hmn_iff]
  constructor
  · rintro ⟨h1, h2⟩ j' (hj | hj)
    · have hb : j.val < k := by omega
      rw [rs, dif_pos hb] at h2
      have e : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) = j' := by ext; exact hj
      rw [e] at h2; simpa using h2
    · rw [ls, dif_neg (by omega)] at h1
      have e : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) = j' := by ext; simp; omega
      rw [e] at h1
      have h3 := hne j' j hj
      have h4 : ¬ r j' < r j := by simpa using h1
      omega
  · intro h1
    constructor
    · rw [ls]; split_ifs with h0
      · simp
      · have := h1 ⟨j.val - 1, by omega⟩ (Or.inr (by simp; omega))
        simp; omega
    · rw [rs]; split_ifs with h0
      · have := h1 ⟨j.val + 1, by omega⟩ (Or.inl rfl)
        simpa using this
      · simp

lemma hmx_line {k : ℕ} (r : Fin (k + 1) → ℤ) (h : RowOK r) (j : Fin (k + 1)) :
    hmx (ls none r j) (rs r j) = true ↔
      ∀ j' : Fin (k + 1), (j.val + 1 = j'.val ∨ j'.val + 1 = j.val) → r j' < r j := by
  have hne : ∀ a b : Fin (k + 1), a.val + 1 = b.val → r b - r a = 1 ∨ r b - r a = -1 := by
    intro a b hab
    have := h ⟨a.val, by omega⟩
    have e1 : (⟨a.val, by omega⟩ : Fin k).succ = b := by ext; simpa using hab
    have e2 : (⟨a.val, by omega⟩ : Fin k).castSucc = a := by ext; simp
    rwa [e1, e2] at this
  rw [hmx_iff]
  constructor
  · rintro ⟨h1, h2⟩ j' (hj | hj)
    · have hb : j.val < k := by omega
      rw [rs, dif_pos hb] at h2
      have e : (⟨j.val + 1, by omega⟩ : Fin (k + 1)) = j' := by ext; exact hj
      rw [e] at h2
      have h3 := hne j j' hj
      have h4 : ¬ r j < r j' := by simpa using h2
      omega
    · rw [ls, dif_neg (by omega)] at h1
      have e : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) = j' := by ext; simp; omega
      rw [e] at h1; simpa using h1
  · intro h1
    constructor
    · rw [ls]; split_ifs with h0
      · simp
      · have := h1 ⟨j.val - 1, by omega⟩ (Or.inr (by simp; omega))
        simpa using this
    · rw [rs]; split_ifs with h0
      · have := h1 ⟨j.val + 1, by omega⟩ (Or.inl rfl)
        simp; omega
      · simp

/-- a height function as a list of rows -/
def gridOf (f : HeightFn (L + 2) (k + 1)) : Fin (L + 2) → Fin (k + 1) → ℤ := fun i j => f.toFun (i, j)

lemma gridOf_row (f : HeightFn (L + 2) (k + 1)) (i : Fin (L + 2)) : RowOK (gridOf f i) := by
  intro j
  have := f.isHeight (i, j.succ) (i, j.castSucc) (by rw [grid_adj]; right; simp)
  exact (abs_eq_one_iff _).1 this

lemma gridOf_col (f : HeightFn (L + 2) (k + 1)) (j : Fin (k + 1)) :
    RowOK (fun i : Fin (L + 2) => gridOf f i j) := by
  intro i
  have := f.isHeight (i.succ, j) (i.castSucc, j) (by rw [grid_adj]; left; simp)
  exact (abs_eq_one_iff _).1 this

lemma numMin_eq (f : HeightFn (L + 2) (k + 1)) : numMin f = MN (fun _ => none) (gridOf f) := by
  classical
  unfold numMin MN
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  have : IsStrictLocalMin f.toFun (i, j) ↔ (hmn (ls none (gridOf f i) j) (rs (gridOf f i) j) &&
      hmn (ls none (fun i => gridOf f i j) i) (rs (fun i => gridOf f i j) i)) = true := by
    rw [Bool.and_eq_true, hmn_line _ (gridOf_row f i), hmn_line _ (gridOf_col f j)]
    constructor
    · intro h
      exact ⟨fun j' hj' => h (i, j') (by rw [grid_adj]; right; exact ⟨hj', rfl⟩),
        fun i' hi' => h (i', j) (by rw [grid_adj]; left; exact ⟨hi', rfl⟩)⟩
    · rintro ⟨h1, h2⟩ ⟨i', j'⟩ hu
      rw [grid_adj] at hu
      rcases hu with ⟨hu, hu'⟩ | ⟨hu, hu'⟩
      · obtain rfl : j = j' := hu'
        exact h2 i' hu
      · obtain rfl : i = i' := hu'
        exact h1 j' hu
  by_cases h : IsStrictLocalMin f.toFun (i, j)
  · rw [if_pos h, this.1 h]; rfl
  · rw [if_neg h, Bool.eq_false_iff.2 fun h' => h (this.2 h')]; rfl

lemma numMax_eq (f : HeightFn (L + 2) (k + 1)) : numMax f = MX (fun _ => none) (gridOf f) := by
  classical
  unfold numMax MX
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  have : IsStrictLocalMax f.toFun (i, j) ↔ (hmx (ls none (gridOf f i) j) (rs (gridOf f i) j) &&
      hmx (ls none (fun i => gridOf f i j) i) (rs (fun i => gridOf f i j) i)) = true := by
    rw [Bool.and_eq_true, hmx_line _ (gridOf_row f i), hmx_line _ (gridOf_col f j)]
    constructor
    · intro h
      exact ⟨fun j' hj' => h (i, j') (by rw [grid_adj]; right; exact ⟨hj', rfl⟩),
        fun i' hi' => h (i', j) (by rw [grid_adj]; left; exact ⟨hi', rfl⟩)⟩
    · rintro ⟨h1, h2⟩ ⟨i', j'⟩ hu
      rw [grid_adj] at hu
      rcases hu with ⟨hu, hu'⟩ | ⟨hu, hu'⟩
      · obtain rfl : j = j' := hu'
        exact h2 i' hu
      · obtain rfl : i = i' := hu'
        exact h1 j' hu
  by_cases h : IsStrictLocalMax f.toFun (i, j)
  · rw [if_pos h, this.1 h]; rfl
  · rw [if_neg h, Bool.eq_false_iff.2 fun h' => h (this.2 h')]; rfl

/-- **The transfer scheme counts height functions.** -/
theorem heightFn_sum [Fintype (HeightFn (L + 2) (k + 1))] (φ : ℕ → ℕ → ℕ) :
    ∑ f : HeightFn (L + 2) (k + 1), φ (numMin f) (numMax f) = total L k φ := by
  classical
  rw [← grids_sum]
  have hdis : ((rows k 0 : Finset _) : Set (Fin (k + 1) → ℤ)).PairwiseDisjoint (exts (L + 1)) := by
    intro r _ r' _ hrr'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg hg'
    exact hrr' ((exts_zero hg).symm.trans (exts_zero hg'))
  rw [← sum_biUnion hdis]
  refine sum_bij (fun f _ => gridOf f) ?_ ?_ ?_ ?_
  · intro f _
    rw [mem_biUnion]
    refine ⟨gridOf f 0, mem_rows.2 ⟨f.corner _ rfl rfl, gridOf_row f 0⟩, ?_⟩
    exact (mem_exts (gridOf_row f 0)).2 ⟨rfl, gridOf_row f, fun i j => gridOf_col f j i⟩
  · intro f _ f' _ h
    ext u
    exact congrFun (congrFun h u.1) u.2
  · intro g hg
    obtain ⟨r, hr, hg⟩ := mem_biUnion.1 hg
    obtain ⟨hr0, hr1⟩ := mem_rows.1 hr
    obtain ⟨h1, h2, h3⟩ := (mem_exts hr1).1 hg
    have hrow : ∀ i (a b : Fin (k + 1)), a.val + 1 = b.val → |g i b - g i a| = 1 := by
      intro i a b hab
      have := h2 i ⟨a.val, by omega⟩
      have e1 : (⟨a.val, by omega⟩ : Fin k).succ = b := by ext; simpa using hab
      have e2 : (⟨a.val, by omega⟩ : Fin k).castSucc = a := by ext; simp
      rw [e1, e2] at this; exact (abs_eq_one_iff _).2 this
    have hcol : ∀ j (a b : Fin (L + 2)), a.val + 1 = b.val → |g b j - g a j| = 1 := by
      intro j a b hab
      have := h3 ⟨a.val, by omega⟩ j
      have e1 : (⟨a.val, by omega⟩ : Fin (L + 1)).succ = b := by ext; simpa using hab
      have e2 : (⟨a.val, by omega⟩ : Fin (L + 1)).castSucc = a := by ext; simp
      rw [e1, e2] at this; exact (abs_eq_one_iff _).2 this
    refine ⟨⟨fun u => g u.1 u.2, ?_, ?_⟩, mem_univ _, rfl⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ hu
      rw [grid_adj] at hu
      rcases hu with ⟨hu | hu, hu'⟩ | ⟨hu | hu, hu'⟩
      · obtain rfl : j = j' := hu'
        rw [abs_sub_comm]; exact hcol j i i' hu
      · obtain rfl : j = j' := hu'
        exact hcol j i' i hu
      · obtain rfl : i = i' := hu'
        rw [abs_sub_comm]; exact hrow i j j' hu
      · obtain rfl : i = i' := hu'
        exact hrow i j' j hu
    · intro u hu1 hu2
      have e1 : u.1 = 0 := Fin.ext hu1
      have e2 : u.2 = 0 := Fin.ext hu2
      show g u.1 u.2 = 0
      rw [e1, e2, h1, hr0]
  · intro f _
    rw [numMin_eq, numMax_eq]

end link

end Miura8
