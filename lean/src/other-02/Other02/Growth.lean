import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Other02.PolyCount

/-!
# Growth: `E_d(m, n) = O((m + n) ^ (d - 2))`

Give every completed extremum the weight `u = 1 / N`.  Summed over all ways to add one row, the
weight of the extrema that are completed now or would be completed if the grid stopped there is at
most a constant times the same weight before the step, and it gains a further factor `u` when a flat
state is left.  Both facts are proved column by column with explicit constants.
-/

open Finset

namespace Miura8

/-- extrema of the current row if it were the last one -/
def lc (v : Bool) (l : Option Bool) (t : List Mv) : ℕ := lmin v l t + lmax v l t
/-- extrema of the previous row if it were the first one -/
def fc (v : Bool) (l : Option Bool) (t : List Mv) : ℕ := fmin v l t + fmax v l t

/-- last-row cell -/
def lcell (v : Bool) (l r : Option Bool) : ℕ := (!v && hmn l r).toNat + (v && hmx l r).toNat
/-- first-row cell -/
def fcell (v : Bool) (l r : Option Bool) : ℕ := (v && hmn l r).toNat + (!v && hmx l r).toNat
/-- middle-row cell -/
def mcell (v v' : Bool) (l r : Option Bool) : ℕ :=
  (!v && v' && hmn l r).toNat + (v && !v' && hmx l r).toNat

lemma lc_nil (v : Bool) (l : Option Bool) : lc v l [] = lcell v l none := rfl
lemma lc_cons (v : Bool) (l : Option Bool) (m : Mv) (t : List Mv) :
    lc v l (m :: t) = lcell v l (some (m.x v)) + lc (m.vn v) (some (m.x v)) t := by
  simp only [lc, lcell, lmin, lmax]; ring
lemma fc_nil (v : Bool) (l : Option Bool) : fc v l [] = fcell v l none := rfl
lemma fc_cons (v : Bool) (l : Option Bool) (m : Mv) (t : List Mv) :
    fc v l (m :: t) = fcell v l (some (m.px v)) + fc (m.vn v) (some (m.px v)) t := by
  simp only [fc, fcell, fmin, fmax]; ring

variable (u : ℚ)

/-- Weighted sum over the ways to continue a row. -/
def B (v : Bool) (l : Option Bool) (v' : Bool) (l' : Option Bool) (t : List Mv) : ℚ :=
  ((tr v l v' t).map fun e => u ^ (e.1 + e.2.1 + lc v' l' e.2.2)).sum

lemma B_nil (v : Bool) (l : Option Bool) (v' : Bool) (l' : Option Bool) :
    B u v l v' l' [] = u ^ (mcell v v' l none + lcell v' l' none) := by
  simp [B, tr, lc_nil, mcell]

lemma list_sum_mul {ι : Type*} (l : List ι) (f : ι → ℚ) (c : ℚ) :
    (l.map fun i => c * f i).sum = c * (l.map f).sum := by
  induction l <;> simp_all [mul_add]

lemma B_cons (v : Bool) (l : Option Bool) (v' : Bool) (l' : Option Bool) (m : Mv) (t : List Mv) :
    B u v l v' l' (m :: t) = u ^ (mcell v v' l (some (m.x v)) + lcell v' l' (some (m.x v))) *
        B u (m.vn v) (some (m.x v)) v' (some (m.x v)) t +
      if v' = m.x v then u ^ (mcell v v' l (some (m.x v)) + lcell v' l' (some (!v'))) *
        B u (m.vn v) (some (m.x v)) (!v') (some (!v')) t else 0 := by
  unfold B
  rw [tr, List.map_append, List.sum_append, List.map_map]
  congr 1
  · rw [← list_sum_mul]
    congr 1; apply List.map_congr_left; intro e _
    have h1 : (Mv.st (m.x v)).x v' = m.x v := by cases m.x v <;> rfl
    have h2 : (Mv.st (m.x v)).vn v' = v' := by cases m.x v <;> rfl
    simp only [Function.comp, lc_cons, h1, h2, mcell, ← pow_add]
    congr 1; ring
  · split_ifs with h
    · rw [List.map_map, ← list_sum_mul]
      congr 1; apply List.map_congr_left; intro e _
      simp only [Function.comp, lc_cons, Mv.x, Mv.vn, mcell, ← pow_add]
      congr 1; ring
    · rfl

/-- baseline -/
def P (v : Bool) (l : Option Bool) (t : List Mv) : ℚ := (1 + u) ^ t.length * (4 * u) ^ lc v l t

lemma P_nil (v : Bool) (l : Option Bool) : P u v l [] = (4 * u) ^ lcell v l none := by
  simp [P, lc_nil]
lemma P_cons (v : Bool) (l : Option Bool) (m : Mv) (t : List Mv) :
    P u v l (m :: t) = (1 + u) * (4 * u) ^ lcell v l (some (m.x v)) *
      P u (m.vn v) (some (m.x v)) t := by
  simp only [P, lc_cons, List.length_cons]; ring

variable {u} (h0 : 0 < u) (h1 : u ≤ 1)
include h0
lemma P_pos (v : Bool) (l : Option Bool) (t : List Mv) : 0 < P u v l t := by
  unfold P; positivity

include h1
set_option maxHeartbeats 1000000 in
/-- One added row costs at most a constant factor. -/
lemma B_le : ∀ (t : List Mv) (v x v' x' : Bool), (x' = x ∨ (x' = v' ∧ v' ≠ x)) →
    B u v (some x) v' (some x') t ≤
      (if x ≠ v ∧ x' = x ∧ v' = v then 2 else 1) * P u v (some x) t := by
  intro t
  induction t with
  | nil =>
    intro v x v' x' hx
    rw [B_nil, P_nil]
    cases v <;> cases x <;> cases v' <;> cases x' <;>
      first
      | (exfalso; revert hx; decide)
      | (simp [mcell, lcell]; try nlinarith)
  | cons m t ih =>
    intro v x v' x' hx
    rw [B_cons, P_cons]
    have hP := P_pos h0 (m.vn v) (some (m.x v)) t
    have i1 := ih (m.vn v) (m.x v) v' (m.x v) (Or.inl rfl)
    have i2 : v' = m.x v → _ := fun h => ih (m.vn v) (m.x v) (!v') (!v')
      (Or.inr ⟨rfl, by rw [← h]; cases v' <;> decide⟩)
    generalize B u (m.vn v) (some (m.x v)) v' (some (m.x v)) t = b1 at *
    generalize B u (m.vn v) (some (m.x v)) (!v') (some (!v')) t = b2 at *
    generalize P u (m.vn v) (some (m.x v)) t = X at *
    clear ih
    have q1 := mul_nonneg h0.le hP.le
    have q2 := mul_nonneg (sub_nonneg.2 h1) hP.le
    have q3 := mul_nonneg h0.le q2
    have q4 := mul_nonneg h0.le q1
    cases m <;> cases v <;> cases x <;> cases v' <;> cases x' <;>
      first
      | (exfalso; revert hx; decide)
      | (simp only [Mv.x, Mv.vn, mcell, lcell, hmn_t, hmn_nf, hmn_ff, hmn_nt, hmn_ft, hmx_f, hmx_nt,
          hmx_tt, hmx_nf, hmx_tf, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.and_true, Bool.and_false, Bool.toNat_true, Bool.toNat_false, ne_eq, reduceCtorEq,
          not_false_eq_true, not_true_eq_false, and_true, and_false, true_and, false_and, if_true,
          if_false, add_zero, zero_add, pow_zero, pow_one, one_mul, true_imp_iff, false_imp_iff,
          Nat.reduceAdd] at i1 i2 ⊢
         have k1 := mul_le_mul_of_nonneg_left i1 h0.le
         have k2 := mul_le_mul_of_nonneg_left k1 h0.le
         first
         | linarith
         | (have k3 := mul_le_mul_of_nonneg_left i2 h0.le
            have k4 := mul_le_mul_of_nonneg_left k3 h0.le
            linarith))

/-- first horizontal step of a flat row -/
def hd (v : Bool) (t : List Mv) : Option Bool := t.head?.map (Mv.x v)

set_option maxHeartbeats 2000000 in
/-- Leaving a flat state gains a factor `u`. -/
lemma B_flat : ∀ (t : List Mv) (v : Bool), Flat t →
    B u v (some v) (!v) (some (!v)) t ≤ u * P u v (some v) t ∧
    B u v (some (!v)) (!v) (some (!v)) t ≤
      (if hd v t = some (!v) then 2 else 1) * (u * P u v (some (!v)) t) ∧
    B u v (some (!v)) v (some v) t ≤
      (if hd v t = some (!v) then 2 * u else if hd v t = none then u else 1) *
        P u v (some (!v)) t ∧
    B u v (some v) v (some v) t ≤ u ^ lc v (some v) t + u * P u v (some v) t ∧
    B u v (some (!v)) v (some (!v)) t ≤ u ^ lc v (some (!v)) t + 2 * (u * P u v (some (!v)) t) := by
  intro t
  induction t with
  | nil =>
    intro v _
    simp only [B_nil, P_nil, lc_nil]
    have := mul_pos h0 h0
    have := mul_nonneg h0.le (sub_nonneg.2 h1)
    cases v <;> simp [mcell, lcell, hd] <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  | cons m t ih =>
    intro v hf
    simp only [B_cons, P_cons, lc_cons]
    have hm : m ≠ Mv.fl := fun h => hf (by simp [h])
    have ht : Flat t := fun h => hf (List.mem_cons_of_mem _ h)
    have hvn : m.vn v = v := by cases m <;> simp_all [Mv.vn]
    rw [hvn]
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih v ht
    have g1 := B_le h0 h1 t v v (!v) v (Or.inl rfl)
    have g2 := B_le h0 h1 t v (!v) v (!v) (Or.inl rfl)
    have g4 := B_le h0 h1 t v v v v (Or.inl rfl)
    have g3 := B_le h0 h1 t v (!v) v v (Or.inr ⟨rfl, by cases v <;> decide⟩)
    have hP := P_pos h0 v (some v) t
    have hP' := P_pos h0 v (some (!v)) t
    generalize hd v t = y at *
    cases m
    case fl => exact absurd rfl hm
    all_goals
      have q1 := mul_pos h0 hP
      have q2 := mul_pos h0 hP'
      have q3 := mul_nonneg (sub_nonneg.2 h1) hP.le
      have q4 := mul_nonneg (sub_nonneg.2 h1) hP'.le
      have q5 := mul_nonneg (sub_nonneg.2 h1) q1.le
      have q6 := mul_nonneg (sub_nonneg.2 h1) q2.le
      have q7 := mul_pos h0 q1
      have q8 := mul_pos h0 q2
      rcases y with _ | _ | _ <;> cases v <;> simp only [Mv.x, Mv.px, Mv.vn, mcell, lcell, fcell, hmn_t, hmn_nf, hmn_ff, hmn_nt, hmn_ft, hmn_nn,
          hmn_fn, hmx_f, hmx_nt, hmx_tt, hmx_nf, hmx_tf, hmx_nn, hmx_tn, Bool.not_true,
          Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
          Bool.toNat_true, Bool.toNat_false, ne_eq, reduceCtorEq, not_false_eq_true,
          not_true_eq_false, and_true, and_false, true_and, false_and, if_true, if_false, add_zero,
          zero_add, pow_zero, pow_one, one_mul, true_imp_iff, false_imp_iff, Nat.reduceAdd, pow_add, hd,
          List.head?_nil, List.head?_cons, Option.map_some', Option.map_none', Option.some.injEq] at a1 a2 a3 a4 a5 g1 g2 g3 g4 hP hP' q1 q2 q3 q4 q5 q6 q7 q8 ⊢ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | linarith
      | linarith [mul_le_mul_of_nonneg_left a1 h0.le, mul_le_mul_of_nonneg_left a2 h0.le,
          mul_le_mul_of_nonneg_left a3 h0.le, mul_le_mul_of_nonneg_left a4 h0.le,
          mul_le_mul_of_nonneg_left a5 h0.le, mul_le_mul_of_nonneg_left g1 h0.le,
          mul_le_mul_of_nonneg_left g2 h0.le, mul_le_mul_of_nonneg_left g3 h0.le,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a3 h0.le) h0.le,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 h0.le) h0.le,
          mul_nonneg h0.le q5, mul_nonneg h0.le q6, mul_nonneg h0.le q3, mul_nonneg h0.le q4,
          mul_pos h0 q7, mul_pos h0 q8]

/-! ### Whole states -/

/-- weight of a state -/
def mu (s : St) : ℕ := lc s.1 none s.2

omit h0 h1 in
lemma trans_sum (s : St) : ((trans s).map fun e => u ^ (e.1 + e.2.1 + mu e.2.2)).sum =
    B u s.1 none true none s.2 + B u s.1 none false none s.2 := by
  simp only [trans, List.map_append, List.sum_append, List.map_map, B, mu]; rfl

omit h0 h1 in
/-- at the left border the state behaves as after a step in the direction of `v` -/
lemma border (v : Bool) (r : Option Bool) : lcell v none r = lcell v (some v) r := by
  cases v <;> rcases r with _ | _ | _ <;> rfl

omit h0 h1 in
lemma border' (v v' : Bool) (r : Option Bool) : mcell v v' none r = mcell v v' (some v) r := by
  cases v <;> cases v' <;> rcases r with _ | _ | _ <;> rfl

omit h0 h1 in
lemma B_border (v v' : Bool) : ∀ t : List Mv, B u v none v' none t = B u v (some v) v' (some v') t
  | [] => by rw [B_nil, B_nil, border, border']
  | m :: t => by rw [B_cons, B_cons, border, border, border']

omit h0 h1 in
lemma lc_border (v : Bool) : ∀ t : List Mv, lc v none t = lc v (some v) t
  | [] => by rw [lc_nil, lc_nil, border]
  | m :: t => by rw [lc_cons, lc_cons, border]

/-- One added row costs at most a constant factor. -/
lemma trans_le (s : St) : ((trans s).map fun e => u ^ (e.1 + e.2.1 + mu e.2.2)).sum ≤
    3 * P u s.1 none s.2 := by
  obtain ⟨v, t⟩ := s
  have g1 := B_le h0 h1 t v v v v (Or.inl rfl)
  have g2 := B_le h0 h1 t v v (!v) (!v) (Or.inr ⟨rfl, by cases v <;> decide⟩)
  have hP := P_pos h0 v (some v) t
  rw [trans_sum]
  simp only [B_border, P, lc_border] at *
  cases v <;> simp at g1 g2 ⊢ <;> linarith

/-- Leaving a flat state gains a factor `u`. -/
lemma trans_flat_le (s : St) (hs : Flat s.2) :
    ((trans s).map fun e => u ^ (e.1 + e.2.1 + mu e.2.2)).sum ≤
      u ^ mu s + 2 * (u * P u s.1 none s.2) := by
  obtain ⟨v, t⟩ := s
  obtain ⟨a1, -, -, a4, -⟩ := B_flat h0 h1 t v hs
  rw [trans_sum]
  simp only [B_border, P, lc_border, mu] at *
  cases v <;> simp at a1 a4 ⊢ <;> linarith

/-- Sum over all pairs of first two rows. -/
def F (v : Bool) (l l' : Option Bool) (k : ℕ) : ℚ :=
  ((allM k).map fun t => u ^ (fc v l t + lc v l' t)).sum

omit h0 h1 in
lemma F_zero (v : Bool) (l l' : Option Bool) : F (u := u) v l l' 0 = u ^ (fcell v l none + lcell v l' none) := by
  simp [F, allM, fc_nil, lc_nil]

omit h0 h1 in
lemma F_succ (v : Bool) (l l' : Option Bool) (k : ℕ) : F (u := u) v l l' (k + 1) =
    u ^ (fcell v l (some true) + lcell v l' (some true)) * F (u := u) v (some true) (some true) k +
    u ^ (fcell v l (some false) + lcell v l' (some false)) * F (u := u) v (some false) (some false) k +
    u ^ (fcell v l (some v) + lcell v l' (some (!v))) * F (u := u) (!v) (some v) (some (!v)) k := by
  simp only [F, allM, List.map_append, List.sum_append, List.map_map, ← list_sum_mul]
  congr 1; congr 1
  all_goals
    congr 1; apply List.map_congr_left; intro t _
    simp only [Function.comp, fc_cons, lc_cons, Mv.x, Mv.px, Mv.vn, ← pow_add]
    congr 1; ring

lemma F_le : ∀ (k : ℕ) (v : Bool), F (u := u) v (some true) (some true) k ≤ u * (1 + 2 * u) ^ k ∧
    F (u := u) v (some false) (some false) k ≤ u * (1 + 2 * u) ^ k ∧
    F (u := u) v (some (!v)) (some v) k ≤ u * (1 + 2 * u) ^ k := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [F_zero]
    cases v <;> simp [fcell, lcell] <;> nlinarith
  | succ k ih =>
    intro v
    simp only [F_succ, pow_succ]
    obtain ⟨a1, a2, a3⟩ := ih v
    obtain ⟨b1, b2, b3⟩ := ih (!v)
    have hG : 0 < (1 + 2 * u) ^ k := by positivity
    generalize (1 + 2 * u) ^ k = G at *
    have q1 := mul_pos h0 hG
    have q2 := mul_pos h0 q1
    have q3 := mul_nonneg (sub_nonneg.2 h1) q1.le
    have q4 := mul_nonneg (sub_nonneg.2 h1) q2.le
    have c1 := mul_le_mul_of_nonneg_left a1 h0.le
    have c2 := mul_le_mul_of_nonneg_left a2 h0.le
    have c3 := mul_le_mul_of_nonneg_left b3 h0.le
    have c4 := mul_le_mul_of_nonneg_left c3 h0.le
    cases v <;> simp [fcell, lcell] at a1 a2 a3 b1 b2 b3 c1 c2 c3 c4 ⊢ <;> refine ⟨?_, ?_, ?_⟩ <;>
      linarith

/-- The first two rows contribute at most `O(u²)`. -/
lemma allS_le (k : ℕ) : ((allS k).map fun s => u ^ (fc s.1 none s.2 + mu s)).sum ≤
    6 * (u ^ 2 * (1 + 2 * u) ^ k) := by
  have key : ∀ v, F (u := u) v none none k ≤ 3 * (u ^ 2 * (1 + 2 * u) ^ k) := by
    intro v
    cases k with
    | zero => rw [F_zero]; cases v <;> simp [fcell, lcell] <;> nlinarith
    | succ k =>
      rw [F_succ, pow_succ (1 + 2 * u) k]
      obtain ⟨a1, a2, -⟩ := F_le h0 h1 k v
      obtain ⟨-, -, b3⟩ := F_le h0 h1 k (!v)
      have hG : 0 < (1 + 2 * u) ^ k := by positivity
      generalize (1 + 2 * u) ^ k = G at *
      have q1 := mul_pos h0 hG
      have q2 := mul_pos h0 q1
      have q3 := mul_pos h0 q2
      have q4 := mul_nonneg (sub_nonneg.2 h1) q2.le
      have c1 := mul_le_mul_of_nonneg_left a1 h0.le
      have c2 := mul_le_mul_of_nonneg_left a2 h0.le
      have c3 := mul_le_mul_of_nonneg_left b3 h0.le
      have c4 := mul_le_mul_of_nonneg_left c3 h0.le
      cases v <;> simp [fcell, lcell] at a1 a2 b3 c1 c2 c3 c4 ⊢ <;> linarith
  have h := add_le_add (key true) (key false)
  simp only [allS, List.map_append, List.sum_append, List.map_map]
  simp only [F, Function.comp_def, mu] at h ⊢
  linarith

end Miura8

namespace Miura8

/-- An extremum of the current row either stays open or is completed. -/
lemma lc_le_tr : ∀ (t : List Mv) (v : Bool) (l : Option Bool) (v' : Bool) (l' : Option Bool),
    (l' = l ∨ l' = some v') → ∀ e ∈ tr v l v' t, lc v l t ≤ e.1 + e.2.1 + lc v' l' e.2.2 := by
  have cell : ∀ (v v' : Bool) (l l' : Option Bool) (x x' : Bool), (l' = l ∨ l' = some v') →
      (x' = x ∨ x' = !v') → lcell v l (some x) ≤ mcell v v' l (some x) + lcell v' l' (some x') := by
    intro v v' l l' x x' h h'
    revert h h'
    cases v <;> cases v' <;> rcases l with _ | _ | _ <;> rcases l' with _ | _ | _ <;> cases x <;>
      cases x' <;> decide
  have cell0 : ∀ (v v' : Bool) (l l' : Option Bool), (l' = l ∨ l' = some v') →
      lcell v l none ≤ mcell v v' l none + lcell v' l' none := by
    intro v v' l l' h
    revert h
    cases v <;> cases v' <;> rcases l with _ | _ | _ <;> rcases l' with _ | _ | _ <;> decide
  intro t
  induction t with
  | nil =>
    intro v l v' l' hl e he
    simp only [tr, List.mem_singleton] at he; subst he
    exact cell0 v v' l l' hl
  | cons m t ih =>
    intro v l v' l' hl e he
    simp only [tr, List.mem_append] at he
    rw [lc_cons]
    rcases he with he | he
    · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
      have h1 : (Mv.st (m.x v)).x v' = m.x v := by cases m.x v <;> rfl
      have h2 : (Mv.st (m.x v)).vn v' = v' := by cases m.x v <;> rfl
      have := ih _ _ v' (some (m.x v)) (Or.inl rfl) e he'
      have c := cell v v' l l' (m.x v) (m.x v) hl (Or.inl rfl)
      simp only [lc_cons, h1, h2, mcell] at c ⊢; omega
    · split_ifs at he with h
      · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
        have := ih _ _ (!v') (some (!v')) (Or.inr rfl) e he'
        have c := cell v v' l l' (m.x v) (!v') hl (Or.inr rfl)
        rw [lc_cons, show Mv.fl.x v' = !v' from rfl, show Mv.fl.vn v' = !v' from rfl]
        simp only [mcell] at c ⊢; omega
      · simp at he

lemma mu_le_trans (s : St) : ∀ e ∈ trans s, mu s ≤ e.1 + e.2.1 + mu e.2.2 := by
  intro e he
  rcases List.mem_append.1 he with he | he <;> obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
  · exact lc_le_tr _ _ _ true none (Or.inl rfl) e he'
  · exact lc_le_tr _ _ _ false none (Or.inl rfl) e he'

/-- the indicator of exactly `d` extrema -/
def dd (d : ℕ) : ℕ → ℕ → ℕ := fun i j => if i + j = d then 1 else 0

lemma gen_dd_shift (L : ℕ) (s : St) (d i j : ℕ) : gen L s (fun x y => dd d (i + x) (j + y)) =
    if i + j ≤ d then gen L s (dd (d - (i + j))) else 0 := by
  have : (fun x y => dd d (i + x) (j + y)) =
      if i + j ≤ d then dd (d - (i + j)) else fun _ _ => 0 := by
    split_ifs with h
    · funext x y; unfold dd; congr 1; apply propext; omega
    · funext x y; unfold dd; rw [if_neg]; omega
  rw [this]; split_ifs
  · rfl
  · exact gen_zero L s

lemma gen_dd_eq_zero : ∀ (L : ℕ) (s : St) (d : ℕ), d < mu s → gen L s (dd d) = 0
  | 0, s, d, h => by
    simp only [gen, dd, mu, lc] at h ⊢; rw [if_neg (by omega)]
  | L + 1, s, d, h => by
    simp only [gen]
    rw [List.sum_eq_zero]
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rw [gen_dd_shift]
    split_ifs with h1
    · have := mu_le_trans s e he
      exact gen_dd_eq_zero L _ _ (by omega)
    · rfl

lemma list_sum_le {ι : Type*} (l : List ι) (f g : ι → ℚ) (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- `(1 + u) ^ k ≤ 2` when `k u ≤ 1 / 2`. -/
lemma one_add_pow_le {u : ℚ} (h0 : 0 < u) (k : ℕ) (h : (k : ℚ) * u ≤ 1 / 2) : (1 + u) ^ k ≤ 2 := by
  have key : ∀ j : ℕ, (j : ℚ) * u ≤ 1 / 2 → (1 + u) ^ j * (1 - j * u) ≤ 1 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have hju : 0 ≤ (j : ℚ) * u := by positivity
      have := ih (by nlinarith)
      have hp : 0 < (1 + u) ^ j := by positivity
      rw [pow_succ]
      have : (1 + u) * (1 - (j + 1) * u) ≤ 1 - j * u := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hp.le]
  have h1 := key k h
  have hp : 0 < (1 + u) ^ k := by positivity
  nlinarith

lemma P_le {u : ℚ} (h0 : 0 < u) (s : St) (k d : ℕ) (hk : s.2.length = k)
    (h : (k : ℚ) * u ≤ 1 / 2) (hd : mu s ≤ d) : P u s.1 none s.2 ≤ 2 * 4 ^ d * u ^ mu s := by
  unfold P
  rw [hk, mul_pow, show lc s.1 none s.2 = mu s from rfl, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul (one_add_pow_le h0 k h) (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
    (by norm_num)

lemma tr_length : ∀ (t : List Mv) (v : Bool) (l : Option Bool) (v' : Bool), ∀ e ∈ tr v l v' t,
    e.2.2.length = t.length := by
  intro t
  induction t with
  | nil => intro v l v' e he; simp only [tr, List.mem_singleton] at he; subst he; rfl
  | cons m t ih =>
    intro v l v' e he
    simp only [tr, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
      simp [ih _ _ _ e he']
    · split_ifs at he with h
      · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
        simp [ih _ _ _ e he']
      · simp at he

lemma trans_length (s : St) : ∀ e ∈ trans s, e.2.2.2.length = s.2.length := by
  intro e he
  rcases List.mem_append.1 he with he | he <;> obtain ⟨e, he', rfl⟩ := List.mem_map.1 he <;>
    exact tr_length _ _ _ _ e he'

/-- Growth of the number of ways to add `L` rows. -/
theorem gen_growth : ∀ d : ℕ, ∃ C : ℚ, 0 ≤ C ∧ ∀ (L k : ℕ) (s : St) (u : ℚ), s.2.length = k →
    0 < u → u ≤ 1 → ((L + k : ℕ) : ℚ) * u ≤ 1 / 2 →
    (gen L s (dd d) : ℚ) * u ^ d ≤ C * u ^ mu s := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    -- one constant for all smaller `d`
    obtain ⟨C, hC0, hC⟩ : ∃ C : ℚ, 0 ≤ C ∧ ∀ d' < d, ∀ (L k : ℕ) (s : St) (u : ℚ),
        s.2.length = k → 0 < u → u ≤ 1 → ((L + k : ℕ) : ℚ) * u ≤ 1 / 2 →
        (gen L s (dd d') : ℚ) * u ^ d' ≤ C * u ^ mu s := by
      choose! c hc0 hc using IH
      refine ⟨∑ i ∈ range d, c i, sum_nonneg fun i hi => hc0 i (mem_range.1 hi), ?_⟩
      intro d' hd' L k s u h1 h2 h3 h4
      refine (hc d' hd' L k s u h1 h2 h3 h4).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact single_le_sum (f := c) (fun i hi => hc0 i (mem_range.1 hi)) (mem_range.2 hd')
    refine ⟨1 + 6 * 4 ^ d * C, by positivity, ?_⟩
    intro L k s u hk h0 h1 hLk
    rcases Nat.lt_or_ge d (mu s) with hd | hd
    · rw [gen_dd_eq_zero L s d hd]; simp; positivity
    have hku : (k : ℚ) * u ≤ 1 / 2 := by
      refine le_trans ?_ hLk; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) L) h0.le]
    have hP := P_le h0 s k d hk hku hd
    have hpos : 0 < u ^ mu s := by positivity
    have h40 : (0 : ℚ) < 4 ^ d := by positivity
    have hzero : (gen 0 s (dd d) : ℚ) * u ^ d ≤ u ^ mu s := by
      simp only [gen, dd]
      split_ifs with h
      · rw [← h]; simp [mu, lc]
      · simp; positivity
    -- transitions with positive cost
    have key : ∀ (L : ℕ), ((L + k : ℕ) : ℚ) * u ≤ 1 / 2 → ∀ O : List (ℕ × ℕ × St),
        (∀ e ∈ O, 1 ≤ e.1 + e.2.1 ∧ e.2.2.2.length = k) →
        ((O.map fun e => gen L e.2.2 fun x y => dd d (e.1 + x) (e.2.1 + y)).sum : ℚ) * u ^ d ≤
          C * (O.map fun e => u ^ (e.1 + e.2.1 + mu e.2.2)).sum := by
      intro L hL O hO
      rw [cast_list_sum, mul_comm, ← list_sum_mul, ← list_sum_mul]
      apply list_sum_le
      intro e he
      obtain ⟨he1, he2⟩ := hO e he
      rw [gen_dd_shift]
      split_ifs with h
      · have := hC (d - (e.1 + e.2.1)) (by omega) L k e.2.2 u he2 h0 h1 hL
        rw [pow_add]
        calc u ^ d * (gen L e.2.2 (dd (d - (e.1 + e.2.1))) : ℚ)
            = u ^ (e.1 + e.2.1) * (gen L e.2.2 (dd (d - (e.1 + e.2.1))) * u ^ (d - (e.1 + e.2.1))) := by
              rw [show u ^ d = u ^ (e.1 + e.2.1) * u ^ (d - (e.1 + e.2.1)) by
                rw [← pow_add]; congr 1; omega]
              ring
          _ ≤ u ^ (e.1 + e.2.1) * (C * u ^ mu e.2.2) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      · simp; positivity
    by_cases hs : Flat s.2
    · -- flat state: sum up the increments
      obtain ⟨O, hO, hO1⟩ := trans_flat s hs
      have hOmem : ∀ e ∈ O, 1 ≤ e.1 + e.2.1 ∧ e.2.2.2.length = k := fun e he =>
        ⟨hO1 e he, (trans_length s e (hO.mem_iff.2 (List.mem_cons_of_mem _ he))).trans hk⟩
      have hflat := trans_flat_le h0 h1 s hs
      rw [(hO.map _).sum_eq, List.map_cons, List.sum_cons] at hflat
      simp only [zero_add] at hflat
      have hinc : ∀ L : ℕ, ((L + k : ℕ) : ℚ) * u ≤ 1 / 2 → (gen L s (dd d) : ℚ) * u ^ d ≤
          u ^ mu s + (L * u) * (C * (4 * 4 ^ d * u ^ mu s)) := by
        intro L
        induction L with
        | zero => intro _; simpa using hzero
        | succ L ih =>
          intro hL
          have hL' : ((L + k : ℕ) : ℚ) * u ≤ 1 / 2 := by
            refine le_trans ?_ hL; push_cast; nlinarith
          have h3 := key L hL' O hOmem
          have h4 : (gen (L + 1) s (dd d) : ℚ) = gen L s (dd d) +
              ((O.map fun e => gen L e.2.2 fun x y => dd d (e.1 + x) (e.2.1 + y)).sum : ℚ) := by
            rw [gen, (hO.map _).sum_eq]; push_cast; simp
          have h5 : C * (O.map fun e => u ^ (e.1 + e.2.1 + mu e.2.2)).sum ≤
              u * (C * (4 * 4 ^ d * u ^ mu s)) := by
            calc _ ≤ C * (2 * (u * P u s.1 none s.2)) :=
                  mul_le_mul_of_nonneg_left (by linarith) hC0
              _ ≤ C * (2 * (u * (2 * 4 ^ d * u ^ mu s))) :=
                  mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hP h0.le]) hC0
              _ = _ := by ring
          rw [h4, add_mul, Nat.cast_succ]
          have := ih hL'
          linarith
      have hLu : (L : ℚ) * u ≤ 1 := by
        refine le_trans ?_ (hLk.trans (by norm_num))
        push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) k) h0.le]
      have hW : 0 ≤ C * (4 ^ d * u ^ mu s) := by positivity
      have hL0 : 0 ≤ (L : ℚ) * u := by positivity
      have := hinc L hLk
      nlinarith [mul_le_mul_of_nonneg_right hLu hW]
    · cases L with
      | zero =>
        have hW : 0 ≤ C * (4 ^ d * u ^ mu s) := by positivity
        linarith
      | succ L =>
        have hL' : ((L + k : ℕ) : ℚ) * u ≤ 1 / 2 := by
          refine le_trans ?_ hLk; push_cast; nlinarith
        have h3 := key L hL' (trans s) fun e he =>
          ⟨trans_not_flat s hs e he, (trans_length s e he).trans hk⟩
        have h4 := trans_le h0 h1 s
        rw [gen]
        calc _ ≤ C * ((trans s).map fun e => u ^ (e.1 + e.2.1 + mu e.2.2)).sum := h3
          _ ≤ C * (3 * (2 * 4 ^ d * u ^ mu s)) := mul_le_mul_of_nonneg_left (by linarith) hC0
          _ ≤ _ := by linarith

/-- **Growth.** The number of height functions with `L + 2` rows, `k + 1` columns and exactly `d`
strict extrema is `O((L + k + 1) ^ (d - 2))`. -/
theorem total_growth (d : ℕ) (hd : 2 ≤ d) : ∃ C : ℚ, ∀ L k : ℕ,
    (total L k (dd d) : ℚ) ≤ C * ((L : ℚ) + k + 1) ^ (d - 2) := by
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℚ, 0 ≤ C ∧ ∀ d' ≤ d, ∀ (L k : ℕ) (s : St) (u : ℚ),
      s.2.length = k → 0 < u → u ≤ 1 → ((L + k : ℕ) : ℚ) * u ≤ 1 / 2 →
      (gen L s (dd d') : ℚ) * u ^ d' ≤ C * u ^ mu s := by
    choose c hc0 hc using gen_growth
    refine ⟨∑ i ∈ range (d + 1), c i, sum_nonneg fun i _ => hc0 i, ?_⟩
    intro d' hd' L k s u h1 h2 h3 h4
    refine (hc d' L k s u h1 h2 h3 h4).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact single_le_sum (f := c) (fun i _ => hc0 i) (mem_range.2 (by omega))
  refine ⟨C * 12 * 4 ^ (d - 2), fun L k => ?_⟩
  set N : ℚ := (L : ℚ) + k + 1 with hN
  have hL0 : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hN0 : 0 < N := by positivity
  set u : ℚ := 1 / (4 * N) with hu
  have h0 : 0 < u := by positivity
  have huN : u * (4 * N) = 1 := by rw [hu]; field_simp
  have h1 : u ≤ 1 := by nlinarith
  have hLk : ((L + k : ℕ) : ℚ) * u ≤ 1 / 2 := by push_cast; nlinarith
  have hku : (k : ℚ) * (2 * u) ≤ 1 / 2 := by nlinarith
  have hlen : ∀ s ∈ allS k, s.2.length = k := by
    have hM : ∀ k, ∀ t ∈ allM k, t.length = k := by
      intro k
      induction k with
      | zero => intro t ht; simp [allM] at ht; simp [ht]
      | succ k ih =>
        intro t ht
        simp only [allM, List.mem_append, List.mem_map] at ht
        rcases ht with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩ <;> simp [ih t ht]
    intro s hs
    rcases List.mem_append.1 hs with hs | hs <;> obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs <;>
      exact hM k t ht
  have key : (total L k (dd d) : ℚ) * u ^ d ≤
      C * ((allS k).map fun s => u ^ (fc s.1 none s.2 + mu s)).sum := by
    rw [total, cast_list_sum, mul_comm, ← list_sum_mul, ← list_sum_mul]
    apply list_sum_le
    intro s hs
    rw [gen_dd_shift]
    split_ifs with h
    · have := hC (d - fc s.1 none s.2) (by omega) L k s u (hlen s hs) h0 h1 hLk
      change u ^ d * (gen L s (dd (d - fc s.1 none s.2)) : ℚ) ≤ _
      have h' : fc s.1 none s.2 ≤ d := h
      calc _ = u ^ fc s.1 none s.2 *
            (gen L s (dd (d - fc s.1 none s.2)) * u ^ (d - fc s.1 none s.2)) := by
              rw [show u ^ d = u ^ fc s.1 none s.2 * u ^ (d - fc s.1 none s.2) by
                rw [← pow_add]; congr 1; omega]
              ring
        _ ≤ u ^ fc s.1 none s.2 * (C * u ^ mu s) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [pow_add]; ring
    · simp; positivity
  have h2 := allS_le h0 h1 k
  have h3 := one_add_pow_le (u := 2 * u) (by positivity) k hku
  have h4 : (total L k (dd d) : ℚ) * u ^ d ≤ C * (6 * (u ^ 2 * 2)) := by
    refine key.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hC0)
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℚ) ≤ u ^ 2)
    linarith
  have h5 : u ^ d = u ^ (d - 2) * u ^ 2 := by rw [← pow_add]; congr 1; omega
  have h6 : (total L k (dd d) : ℚ) * u ^ (d - 2) ≤ C * 12 := by
    have hu2 : 0 < u ^ 2 := by positivity
    rw [h5] at h4
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hu2]
  have h7 : u ^ (d - 2) * (4 * N) ^ (d - 2) = 1 := by rw [← mul_pow, huN, one_pow]
  calc (total L k (dd d) : ℚ) = (total L k (dd d) * u ^ (d - 2)) * (4 * N) ^ (d - 2) := by
        rw [mul_assoc, h7, mul_one]
    _ ≤ C * 12 * (4 * N) ^ (d - 2) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by rw [mul_pow]; ring

end Miura8
