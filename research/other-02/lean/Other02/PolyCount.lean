import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Other02.Transfer

/-!
# Adding rows: the counts are eventually polynomial

With `a` minima and `b` maxima still to be completed, the number of ways to add `L` rows after a
state is a polynomial in `L` of degree less than `a + b`, from an explicit threshold on.  The proof
is by induction on `a + b`: an added row without an extremum only repeats a flat state.
-/

open Finset

namespace Miura8

/-- `f (T + x)` is a combination of `C(x, k)` with `k < D`. -/
def EvPoly (D T : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ c : ℕ → ℚ, ∀ x : ℕ, f (T + x) = ∑ k ∈ range D, c k * (x.choose k : ℚ)

lemma EvPoly.zero (D T : ℕ) : EvPoly D T (fun _ => 0) := ⟨fun _ => 0, by simp⟩

lemma EvPoly.add {D T : ℕ} {f g : ℕ → ℚ} (hf : EvPoly D T f) (hg : EvPoly D T g) :
    EvPoly D T (fun L => f L + g L) := by
  obtain ⟨c, hc⟩ := hf; obtain ⟨d, hd⟩ := hg
  exact ⟨fun k => c k + d k, fun x => by simp only [hc, hd, add_mul, sum_add_distrib]⟩

lemma EvPoly.congr {D T : ℕ} {f g : ℕ → ℚ} (hf : EvPoly D T f) (h : ∀ L, f L = g L) :
    EvPoly D T g := by
  obtain rfl : f = g := funext h
  exact hf

lemma EvPoly.monoD {D D' T : ℕ} {f : ℕ → ℚ} (hf : EvPoly D T f) (h : D ≤ D') : EvPoly D' T f := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun k => if k < D then c k else 0, fun x => ?_⟩
  rw [hc, ← sum_subset (range_mono h)]
  · exact sum_congr rfl fun k hk => by simp [mem_range.1 hk]
  · intro k _ hk; simp [show ¬ k < D by simpa using hk]

lemma EvPoly.shift {D T : ℕ} {f : ℕ → ℚ} (hf : EvPoly D T f) : EvPoly D (T + 1) f := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun k => c k + if k + 1 < D then c (k + 1) else 0, fun x => ?_⟩
  rw [show T + 1 + x = T + (x + 1) by ring, hc]
  cases D with
  | zero => simp
  | succ D =>
    rw [sum_range_succ', sum_range_succ]
    simp only [add_mul, sum_add_distrib, Nat.choose_succ_succ, Nat.cast_add, mul_add]
    have h2 := sum_range_succ (fun k => c k * (x.choose k : ℚ)) D
    rw [sum_range_succ' (fun k => c k * (x.choose k : ℚ))] at h2
    simp only [lt_irrefl, if_false, zero_mul, Nat.choose_zero_right, Nat.succ_eq_add_one] at h2 ⊢
    have : ∑ k ∈ range D, (if k + 1 < D + 1 then c (k + 1) else 0) * (x.choose k : ℚ) =
        ∑ k ∈ range D, c (k + 1) * (x.choose k : ℚ) :=
      sum_congr rfl fun k hk => by rw [if_pos (by have := mem_range.1 hk; omega)]
    rw [this]; linarith

lemma EvPoly.monoT {D T T' : ℕ} {f : ℕ → ℚ} (hf : EvPoly D T f) (h : T ≤ T') : EvPoly D T' f := by
  induction T', h using Nat.le_induction with
  | base => exact hf
  | succ n _ ih => exact ih.shift

lemma EvPoly.mono {D D' T T' : ℕ} {f : ℕ → ℚ} (hf : EvPoly D T f) (hD : D ≤ D') (hT : T ≤ T') :
    EvPoly D' T' f := (hf.monoD hD).monoT hT

lemma EvPoly.of_succ {D T : ℕ} {f : ℕ → ℚ} (hf : EvPoly D T fun L => f (L + 1)) :
    EvPoly D (T + 1) f := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun x => by rw [← hc]; congr 1; ring⟩

/-- Summation raises the degree by one and keeps the threshold. -/
lemma EvPoly.of_diff {D T : ℕ} {f g : ℕ → ℚ} (hg : EvPoly D T g)
    (h : ∀ L, f (L + 1) = f L + g L) : EvPoly (D + 1) T f := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨fun k => if k = 0 then f T else c (k - 1), fun x => ?_⟩
  induction x with
  | zero => rw [sum_range_succ']; simp
  | succ x ih =>
    rw [← add_assoc, h, ih, hc, sum_range_succ', sum_range_succ']
    simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, sum_add_distrib]
    simp
    ring

lemma EvPoly.list_sum {ι : Type*} {D T : ℕ} (l : List ι) (f : ι → ℕ → ℚ)
    (h : ∀ i ∈ l, EvPoly D T (f i)) : EvPoly D T fun L => (l.map fun i => f i L).sum := by
  induction l with
  | nil => simpa using EvPoly.zero D T
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-! ### Indicator weights -/

/-- the indicator of exactly `a` minima and `b` maxima -/
def dl (a b : ℕ) : ℕ → ℕ → ℕ := fun i j => if i = a ∧ j = b then 1 else 0

lemma dl_shift (a b i j : ℕ) : (fun x y => dl a b (i + x) (j + y)) =
    if i ≤ a ∧ j ≤ b then dl (a - i) (b - j) else fun _ _ => 0 := by
  split_ifs with h
  · funext x y; unfold dl; congr 1; apply propext; omega
  · funext x y; unfold dl; rw [if_neg]; omega

lemma gen_zero : ∀ (L : ℕ) (s : St), gen L s (fun _ _ => 0) = 0
  | 0, s => rfl
  | L + 1, s => by
    simp only [gen, gen_zero L]
    induction trans s <;> simp_all

lemma gen_shift (L : ℕ) (s : St) (a b i j : ℕ) : gen L s (fun x y => dl a b (i + x) (j + y)) =
    if i ≤ a ∧ j ≤ b then gen L s (dl (a - i) (b - j)) else 0 := by
  rw [dl_shift]; split_ifs
  · rfl
  · exact gen_zero L s

lemma cast_list_sum {ι : Type*} (l : List ι) (f : ι → ℕ) :
    ((l.map f).sum : ℚ) = (l.map fun i => (f i : ℚ)).sum := by
  induction l <;> simp_all

/-- The counts are eventually polynomial in the number of added rows. -/
theorem gen_evPoly : ∀ d a b : ℕ, a + b = d → ∀ s : St,
    EvPoly d (d - 1) (fun L => (gen L s (dl a b) : ℚ)) ∧
    (Flat s.2 → EvPoly d (d - 2) (fun L => (gen L s (dl a b) : ℚ))) ∧
    (¬ Flat s.2 → EvPoly (d - 1) (d - 1) (fun L => (gen L s (dl a b) : ℚ))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
    intro a b hab s
    have hlast := (last_aux s.2 s.1 none).1 (by simp)
    -- the sum over transitions with positive cost
    have key : ∀ O : List (ℕ × ℕ × St), (∀ e ∈ O, 1 ≤ e.1 + e.2.1) →
        EvPoly (d - 1) (d - 2)
          (fun L => ((O.map fun e => gen L e.2.2 fun x y => dl a b (e.1 + x) (e.2.1 + y)).sum : ℚ)) := by
      intro O hO
      refine (EvPoly.list_sum O _ fun e he => ?_).congr fun L => (cast_list_sum _ _).symm
      have h1 := hO e he
      by_cases h : e.1 ≤ a ∧ e.2.1 ≤ b
      · refine ((IH (a - e.1 + (b - e.2.1)) (by omega) _ _ rfl e.2.2).1.mono (D' := d - 1)
          (T' := d - 2) (by omega) (by omega)).congr fun L => ?_
        rw [gen_shift, if_pos h]
      · refine (EvPoly.zero _ _).congr fun L => ?_
        rw [gen_shift, if_neg h]; simp
    have hflat : Flat s.2 → EvPoly d (d - 2) (fun L => (gen L s (dl a b) : ℚ)) := by
      intro hs
      obtain ⟨O, hO, hO1⟩ := trans_flat s hs
      have hrec : ∀ L, (gen (L + 1) s (dl a b) : ℚ) = gen L s (dl a b) +
          ((O.map fun e => gen L e.2.2 fun x y => dl a b (e.1 + x) (e.2.1 + y)).sum : ℚ) := by
        intro L
        rw [gen, (hO.map _).sum_eq]; push_cast; simp
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · -- nothing left to complete: no height function
        have h0 : ∀ L, (gen L s (dl a b) : ℚ) = 0 := by
          intro L
          induction L with
          | zero =>
            simp only [gen, dl]; rw [if_neg (by omega)]; simp
          | succ L ih =>
            rw [hrec, ih]
            obtain ⟨c, hc⟩ := key O hO1
            have := hc L
            simpa using this
        exact (EvPoly.zero _ _).congr fun L => (h0 L).symm
      · have := (key O hO1).of_diff (f := fun L => (gen L s (dl a b) : ℚ)) hrec
        rwa [show d - 1 + 1 = d by omega] at this
    have hnot : ¬ Flat s.2 → EvPoly (d - 1) (d - 1) (fun L => (gen L s (dl a b) : ℚ)) := by
      intro hs
      have hk := key (trans s) (trans_not_flat s hs)
      have h2 := hlast.2 hs
      rcases Nat.lt_or_ge d 2 with hd | hd
      · refine (EvPoly.zero _ _).congr fun L => ?_
        cases L with
        | zero => simp only [gen, dl]; rw [if_neg (by omega)]; simp
        | succ L =>
          obtain ⟨c, hc⟩ := hk
          have := hc L
          rw [show d - 2 + L = L by omega, show d - 1 = 0 by omega] at this
          rw [gen]; simpa using this.symm
      · have := EvPoly.of_succ (f := fun L => (gen L s (dl a b) : ℚ)) (hk.congr fun L => rfl)
        rwa [show d - 2 + 1 = d - 1 by omega] at this
    refine ⟨?_, hflat, hnot⟩
    by_cases hs : Flat s.2
    · exact (hflat hs).monoT (by omega)
    · exact (hnot hs).monoD (by omega)

/-- With eight extrema in all, the count of height functions with `L + 2` rows is a polynomial of
degree at most `6` in `L` from `L = 5` on. -/
theorem total_evPoly (a b : ℕ) (hab : a + b = 8) (k : ℕ) :
    EvPoly 7 5 (fun L => (total L k (dl a b) : ℚ)) := by
  refine (EvPoly.list_sum (allS k) _ fun s _ => ?_).congr fun L => (cast_list_sum _ _).symm
  have hfirst := (first_aux s.2 s.1 none).1 (by simp)
  by_cases h : fmin s.1 none s.2 ≤ a ∧ fmax s.1 none s.2 ≤ b
  · have := gen_evPoly _ (a - fmin s.1 none s.2) (b - fmax s.1 none s.2) rfl s
    refine EvPoly.congr (f := fun L => (gen L s (dl (a - fmin s.1 none s.2)
      (b - fmax s.1 none s.2)) : ℚ)) ?_ fun L => by rw [gen_shift, if_pos h]
    by_cases hs : Flat s.2
    · exact (this.2.1 hs).mono (by omega) (by omega)
    · have h2 := hfirst.2 hs
      exact (this.2.2 hs).mono (by omega) (by omega)
  · refine (EvPoly.zero _ _).congr fun L => ?_
    rw [gen_shift, if_neg h]; simp

end Miura8
