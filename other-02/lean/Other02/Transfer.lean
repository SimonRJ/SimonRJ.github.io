import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transfer scheme

A height function is read row by row.  A *state* records a row together with the vertical steps
that lead into it from the previous row.  A state is stored as the first vertical step
(`true` = up by one) and a list of moves, one for each pair of neighbouring columns:

* `su`: both rows step up, and the vertical step stays the same;
* `sd`: both rows step down, and the vertical step stays the same;
* `fl`: the vertical step flips.  Then the horizontal step of the two rows is forced.

`trans s` lists all ways to add one more row, with the number of strict minima and strict maxima
that this completes in the current row.  `gen L s φ` sums `φ (minima) (maxima)` over all ways to
add `L` more rows.
-/

namespace Miura8

/-- Moves between neighbouring columns of a state. -/
inductive Mv | su | sd | fl
  deriving DecidableEq

namespace Mv
/-- vertical step in the next column -/
def vn (v : Bool) : Mv → Bool | su => v | sd => v | fl => !v
/-- horizontal step of the current row -/
def x (v : Bool) : Mv → Bool | su => true | sd => false | fl => !v
/-- horizontal step of the previous row -/
def px (v : Bool) : Mv → Bool | su => true | sd => false | fl => v
/-- the straight move with horizontal step `x` -/
def st (x : Bool) : Mv := bif x then su else sd
end Mv

/-- horizontal local minimum, from the left step and the right step (`none` at the border) -/
def hmn : Option Bool → Option Bool → Bool
  | some true, _ => false
  | _, some false => false
  | _, _ => true
/-- horizontal local maximum -/
def hmx : Option Bool → Option Bool → Bool
  | some false, _ => false
  | _, some true => false
  | _, _ => true

section
variable (r : Option Bool)
@[simp] lemma hmn_t : hmn (some true) r = false := by rcases r with _ | _ | _ <;> rfl
@[simp] lemma hmn_nf : hmn none (some false) = false := rfl
@[simp] lemma hmn_ff : hmn (some false) (some false) = false := rfl
@[simp] lemma hmn_nn : hmn none none = true := rfl
@[simp] lemma hmn_nt : hmn none (some true) = true := rfl
@[simp] lemma hmn_fn : hmn (some false) none = true := rfl
@[simp] lemma hmn_ft : hmn (some false) (some true) = true := rfl
@[simp] lemma hmx_f : hmx (some false) r = false := by rcases r with _ | _ | _ <;> rfl
@[simp] lemma hmx_nt : hmx none (some true) = false := rfl
@[simp] lemma hmx_tt : hmx (some true) (some true) = false := rfl
@[simp] lemma hmx_nn : hmx none none = true := rfl
@[simp] lemma hmx_nf : hmx none (some false) = true := rfl
@[simp] lemma hmx_tn : hmx (some true) none = true := rfl
@[simp] lemma hmx_tf : hmx (some true) (some false) = true := rfl
end

/-- All rows that can follow, with the numbers of strict minima and maxima completed. `v` is the
vertical step into the current row, `l` its left step, `v'` the vertical step out of it. -/
def tr : Bool → Option Bool → Bool → List Mv → List (ℕ × ℕ × List Mv)
  | v, l, v', [] => [((!v && v' && hmn l none).toNat, (v && !v' && hmx l none).toNat, [])]
  | v, l, v', m :: t =>
    (tr (m.vn v) (some (m.x v)) v' t).map (fun e =>
      ((!v && v' && hmn l (some (m.x v))).toNat + e.1,
       (v && !v' && hmx l (some (m.x v))).toNat + e.2.1, Mv.st (m.x v) :: e.2.2)) ++
    if v' = m.x v then (tr (m.vn v) (some (m.x v)) (!v') t).map (fun e =>
      ((!v && v' && hmn l (some (m.x v))).toNat + e.1,
       (v && !v' && hmx l (some (m.x v))).toNat + e.2.1, Mv.fl :: e.2.2)) else []

/-- States: first vertical step and moves. -/
abbrev St := Bool × List Mv

/-- All transitions from a state. -/
def trans (s : St) : List (ℕ × ℕ × St) :=
  (tr s.1 none true s.2).map (fun e => (e.1, e.2.1, (true, e.2.2))) ++
  (tr s.1 none false s.2).map (fun e => (e.1, e.2.1, (false, e.2.2)))

/-- strict minima of a last row -/
def lmin : Bool → Option Bool → List Mv → ℕ
  | v, l, [] => (!v && hmn l none).toNat
  | v, l, m :: t => (!v && hmn l (some (m.x v))).toNat + lmin (m.vn v) (some (m.x v)) t
/-- strict maxima of a last row -/
def lmax : Bool → Option Bool → List Mv → ℕ
  | v, l, [] => (v && hmx l none).toNat
  | v, l, m :: t => (v && hmx l (some (m.x v))).toNat + lmax (m.vn v) (some (m.x v)) t
/-- strict minima of a first row (the row before the state) -/
def fmin : Bool → Option Bool → List Mv → ℕ
  | v, l, [] => (v && hmn l none).toNat
  | v, l, m :: t => (v && hmn l (some (m.px v))).toNat + fmin (m.vn v) (some (m.px v)) t
/-- strict maxima of a first row (the row before the state) -/
def fmax : Bool → Option Bool → List Mv → ℕ
  | v, l, [] => (!v && hmx l none).toNat
  | v, l, m :: t => (!v && hmx l (some (m.px v))).toNat + fmax (m.vn v) (some (m.px v)) t

/-- Sum of `φ (minima) (maxima)` over all ways to add `L` rows after the state `s`. -/
def gen : ℕ → St → (ℕ → ℕ → ℕ) → ℕ
  | 0, s, φ => φ (lmin s.1 none s.2) (lmax s.1 none s.2)
  | L + 1, s, φ => ((trans s).map fun e => gen L e.2.2 fun a b => φ (e.1 + a) (e.2.1 + b)).sum

/-- All move lists of length `k`. -/
def allM : ℕ → List (List Mv)
  | 0 => [[]]
  | k + 1 => (allM k).map (Mv.su :: ·) ++ (allM k).map (Mv.sd :: ·) ++ (allM k).map (Mv.fl :: ·)

/-- All states of width `k + 1`. -/
def allS (k : ℕ) : List St := (allM k).map (fun t => (true, t)) ++ (allM k).map (fun t => (false, t))

/-- Sum over all height functions with `L + 2` rows and `k + 1` columns. -/
def total (L k : ℕ) (φ : ℕ → ℕ → ℕ) : ℕ :=
  ((allS k).map fun s => gen L s fun a b => φ (fmin s.1 none s.2 + a) (fmax s.1 none s.2 + b)).sum

/-- A state whose vertical steps are all equal. -/
def Flat (t : List Mv) : Prop := Mv.fl ∉ t

@[simp] lemma flat_nil : Flat [] := by simp [Flat]
@[simp] lemma flat_fl (t : List Mv) : ¬ Flat (Mv.fl :: t) := by simp [Flat]
@[simp] lemma flat_su (t : List Mv) : Flat (Mv.su :: t) ↔ Flat t := by simp [Flat]
@[simp] lemma flat_sd (t : List Mv) : Flat (Mv.sd :: t) ↔ Flat t := by simp [Flat]

/-! ### Rows without a strict extremum -/

lemma cost_pos_of_ne : ∀ (t : List Mv) (v : Bool) (l : Option Bool), l ≠ some (!v) →
    ∀ e ∈ tr v l (!v) t, 1 ≤ e.1 + e.2.1 := by
  intro t
  induction t with
  | nil =>
    intro v l hl e he
    simp only [tr, List.mem_singleton] at he; subst he
    cases v <;> rcases l with _ | _ | _ <;> simp at hl ⊢
  | cons m t ih =>
    intro v l hl e he
    simp only [tr, List.mem_append, List.mem_map] at he
    by_cases hx : m.x v = v
    · rw [hx, if_neg (by cases v <;> simp)] at he
      have hvn : m.vn v = v := by cases m <;> cases v <;> simp_all [Mv.x, Mv.vn]
      rcases he with ⟨e, he, rfl⟩ | he
      · rw [hvn] at he
        have := ih v (some v) (by cases v <;> simp) e he
        dsimp only; omega
      · simp at he
    · have hx' : m.x v = !v := by cases v <;> simp_all
      have hc : 1 ≤ ((!v && !v && hmn l (some (m.x v))).toNat + (v && !(!v) && hmx l (some (m.x v))).toNat) := by
        rw [hx']; cases v <;> rcases l with _ | _ | _ <;> simp at hl ⊢
      rcases he with ⟨e, he, rfl⟩ | he
      · dsimp only; omega
      · split_ifs at he
        · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
          dsimp only; omega
        · simp at he

lemma cost_zero : ∀ (t : List Mv) (v : Bool) (l : Option Bool),
    ∀ e ∈ tr v l v t, e.1 + e.2.1 = 0 → e.2.2 = t ∧ Flat t := by
  intro t
  induction t with
  | nil => intro v l e he _; simp only [tr, List.mem_singleton] at he; subst he; simp [Flat]
  | cons m t ih =>
    intro v l e he h0
    simp only [tr, List.mem_append, List.mem_map] at he
    rcases he with ⟨e, he, rfl⟩ | he
    · cases m
      · obtain ⟨h1, h2⟩ := ih _ _ e he (by simp at h0; omega)
        exact ⟨by simp [Mv.st, Mv.x, h1], by simpa [Flat] using h2⟩
      · obtain ⟨h1, h2⟩ := ih _ _ e he (by simp at h0; omega)
        exact ⟨by simp [Mv.st, Mv.x, h1], by simpa [Flat] using h2⟩
      · have := cost_pos_of_ne t (!v) (some (!v)) (by simp) e (by simpa [Mv.x, Mv.vn] using he)
        simp at h0; omega
    · split_ifs at he with h
      · simp only [List.mem_map] at he
        obtain ⟨e, he, rfl⟩ := he
        have hm : m.vn v = v := by cases m <;> simp_all [Mv.x, Mv.vn]
        have := cost_pos_of_ne t v (some v) (by simp) e (by rw [hm, ← h] at he; exact he)
        simp at h0; omega
      · simp at he

/-- From a flat state there is exactly one free transition, and it leads back to the state. -/
lemma tr_flat : ∀ (t : List Mv) (v : Bool) (l : Option Bool), Flat t →
    ∃ O, tr v l v t = (0, 0, t) :: O ∧ ∀ e ∈ O, 1 ≤ e.1 + e.2.1 := by
  intro t
  induction t with
  | nil => intro v l _; exact ⟨[], by simp [tr], by simp⟩
  | cons m t ih =>
    intro v l hf
    have hm : m ≠ Mv.fl := fun h => hf (by simp [h])
    have ht : Flat t := fun h => hf (List.mem_cons_of_mem _ h)
    have hvn : m.vn v = v := by cases m <;> simp_all [Mv.vn]
    have hst : Mv.st (m.x v) = m := by cases m <;> simp_all [Mv.st, Mv.x]
    obtain ⟨O, hO, hO1⟩ := ih v (some (m.x v)) ht
    refine ⟨_, by rw [tr, hvn, hO, List.map_cons, List.cons_append]; simp [hst]; rfl, ?_⟩
    intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
      have := hO1 e he'; dsimp only; omega
    · split_ifs at he with h
      · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
        have := cost_pos_of_ne t v (some (m.x v)) (by rw [← h]; simp) e he'
        dsimp only; omega
      · simp at he

lemma trans_flat (s : St) (hs : Flat s.2) : ∃ O : List (ℕ × ℕ × St),
    (trans s).Perm ((0, 0, s) :: O) ∧ ∀ e ∈ O, 1 ≤ e.1 + e.2.1 := by
  obtain ⟨v, t⟩ := s
  obtain ⟨O, hO, hO1⟩ := tr_flat t v none hs
  have h2 := cost_pos_of_ne t v none (by simp)
  refine ⟨O.map (fun e => (e.1, e.2.1, (v, e.2.2))) ++
    (tr v none (!v) t).map (fun e => (e.1, e.2.1, (!v, e.2.2))), ?_, ?_⟩
  · cases v
    · simp only [trans, hO, List.map_cons, Bool.not_false]
      exact List.perm_append_comm
    · simp only [trans, hO, List.map_cons, Bool.not_true, List.cons_append]
      exact List.Perm.refl _
  · intro e he
    rcases List.mem_append.1 he with he | he <;> obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    · exact hO1 e he'
    · exact h2 e he'

lemma trans_not_flat (s : St) (hs : ¬ Flat s.2) : ∀ e ∈ trans s, 1 ≤ e.1 + e.2.1 := by
  obtain ⟨v, t⟩ := s
  have h1 : ∀ e ∈ tr v none v t, 1 ≤ e.1 + e.2.1 := fun e he => by
    by_contra h
    exact hs (cost_zero t v none e he (by omega)).2
  have h2 := cost_pos_of_ne t v none (by simp)
  intro e he
  rcases List.mem_append.1 he with he | he <;> obtain ⟨e, he', rfl⟩ := List.mem_map.1 he <;>
    cases v <;> first | exact h1 e he' | exact h2 e he'

/-! ### First and last rows -/

lemma last_aux : ∀ (t : List Mv) (v : Bool) (l : Option Bool),
    (l ≠ some (!v) → 1 ≤ lmin v l t + lmax v l t ∧ (¬ Flat t → 2 ≤ lmin v l t + lmax v l t)) ∧
    (¬ Flat t → 1 ≤ lmin v l t + lmax v l t) := by
  intro t
  induction t with
  | nil =>
    intro v l
    cases v <;> rcases l with _ | _ | _ <;> simp [lmin, lmax]
  | cons m t ih =>
    intro v l
    have := ih (m.vn v) (some (m.x v))
    cases m <;> cases v <;> rcases l with _ | _ | _ <;>
      simp only [lmin, lmax, Mv.x, Mv.vn, flat_su, flat_sd, flat_fl, hmn_t, hmn_nf, hmn_ff, hmn_nt, hmn_ft,
        hmx_f, hmx_nt, hmx_tt, hmx_nf, hmx_tf, Bool.not_true, Bool.not_false, Bool.true_and,
        Bool.false_and, Bool.toNat_true, Bool.toNat_false, ne_eq, reduceCtorEq, not_false_eq_true,
        not_true_eq_false, Option.some.injEq, true_imp_iff, false_imp_iff, true_and] at this ⊢ <;>
      by_cases h : Flat t <;> simp only [h, not_true_eq_false, not_false_eq_true, true_imp_iff,
        false_imp_iff, and_true, true_and] at this ⊢ <;> omega

lemma first_aux : ∀ (t : List Mv) (v : Bool) (l : Option Bool),
    (l ≠ some v → 1 ≤ fmin v l t + fmax v l t ∧ (¬ Flat t → 2 ≤ fmin v l t + fmax v l t)) ∧
    (¬ Flat t → 1 ≤ fmin v l t + fmax v l t) := by
  intro t
  induction t with
  | nil =>
    intro v l
    cases v <;> rcases l with _ | _ | _ <;> simp [fmin, fmax]
  | cons m t ih =>
    intro v l
    have := ih (m.vn v) (some (m.px v))
    cases m <;> cases v <;> rcases l with _ | _ | _ <;>
      simp only [fmin, fmax, Mv.px, Mv.vn, flat_su, flat_sd, flat_fl, hmn_t, hmn_nf, hmn_ff, hmn_nt, hmn_ft,
        hmx_f, hmx_nt, hmx_tt, hmx_nf, hmx_tf, Bool.not_true, Bool.not_false, Bool.true_and,
        Bool.false_and, Bool.toNat_true, Bool.toNat_false, ne_eq, reduceCtorEq, not_false_eq_true,
        not_true_eq_false, Option.some.injEq, true_imp_iff, false_imp_iff, true_and] at this ⊢ <;>
      by_cases h : Flat t <;> simp only [h, not_true_eq_false, not_false_eq_true, true_imp_iff,
        false_imp_iff, and_true, true_and] at this ⊢ <;> omega

end Miura8
