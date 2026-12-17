import CoreStep
import NecklaceCount

/-! Structural reduction of the conjecture on the original permutation rows.
This is a conditional theorem. The analytic estimates, the split identities,
and the assembly of actual raw factors into the stated classes are external
obligations. There is no finite search hypothesis in this reduction. -/
namespace CoreStep
open OPAC016 FromCore Finset CauchyProduct
noncomputable section
set_option maxHeartbeats 1400000

/-- Add the remaining odd blocks and the optional length-five block.
The difference identities allow a shift of the final row via Built.shift. -/
inductive Extras (f : ZSeq) : ZSeq → Prop where
  | none : Extras f f
  | five (g : ZSeq) (S : Finset ℤ) (t : ℤ) (ht : 2 ≤ t)
      (full : ∀ i, diff f i ≠ 0 → i ∈ S)
      (e : diff g = conv S (FiveLocal.kernel t) (diff f)) : Extras f g
  | odds (g u : ZSeq) (S : Finset ℤ) (d a : ℤ)
      (prod : Ordered u d a) (size : 3 ≤ d)
      (full : ∀ i, diff f i ≠ 0 → i ∈ S)
      (e : diff g = conv S (forward u d) (diff f)) : Extras f g
  | both (g h u : ZSeq) (S V : Finset ℤ) (d a : ℤ)
      (prod : Ordered u d a) (size : 3 ≤ d)
      (full : ∀ i, diff f i ≠ 0 → i ∈ S)
      (fullG : ∀ i, diff g i ≠ 0 → i ∈ V)
      (t : ℤ) (ht : 2 ≤ t)
      (e : diff g = conv S (FiveLocal.kernel t) (diff f))
      (e' : diff h = conv V (forward u d) (diff g)) : Extras f h

theorem Extras.turn {f g : ZSeq} (e : Extras f g) {p : ℤ} (h : Core f p) :
    Turn (diff g) := by
  cases e with
  | none => exact h.turn
  | five g S t ht full eq => rw [eq];exact h.fivesOnly S t ht full
  | odds g u S d a prod size full eq => rw [eq];exact h.allOdd prod size S full
  | both g k u S V d a prod size full fullG t ht eq eg =>
    rw [eg];exact h.allMixed prod size S V g full fullG t ht eq

inductive Built (n : ℕ → ℕ) : ZSeq → Prop where
  | start (S : Finset ℕ) (valid : Eligible n S) (g : ZSeq)
      (extra : Extras (row n S) g) : Built n g
  | shift (g : ZSeq) (a : ℤ) (prev : Built n g) : Built n (fun i => g (i-a))
  | append (g f h : ZSeq) (S : Finset ℤ) (prev : Built n g) (positive : TP f)
      (e : diff h = conv S f (diff g)) : Built n h

theorem Built.turn {n : ℕ → ℕ} {a l u b : Finset ℕ → ℤ} (h : Inputs n a l u b)
    {g : ZSeq} (e : Built n g) : Turn (diff g) := by
  induction e with
  | start S valid h0 extra =>
    obtain ⟨_,_,_,c⟩ := inductionCore h S valid
    exact extra.turn c
  | shift g d _ ih =>
    intro i j ij neg
    have move (k : ℤ) : diff (fun r => g (r-d)) k = diff g (k-d) := by
      simp only [diff,show k-1-d=k-d-1 by omega]
    rw [move] at neg ⊢
    exact ih _ _ (by omega) neg
  | append g f h S _ pos eq ih => exact preserveDiff S f g h pos ih eq

def actual (n : ℕ) (m : ℕ → ℕ) : ZSeq := fun k =>
  if k<0 then 0 else Valley.hookRow n m k.toNat

theorem fromTurn (n : ℕ) (m : ℕ → ℕ) (h : Turn (diff (actual n m))) :
    Band.Unimodal (Valley.hookRow n m) := by
  classical
  let f := Valley.hookRow n m
  have d (i : ℕ) : diff (actual n m) (↑i+1) = f (i+1)-f i := by
    unfold diff actual f
    rw [show (i:ℤ)+1-1=i by omega, if_neg (show ¬ (i:ℤ)+1<0 by omega),
      if_neg (show ¬ (i:ℤ)<0 by omega),show ((i:ℤ)+1).toNat=i+1 by omega,Int.toNat_natCast]
  by_cases any : ∃ i, f (i+1)<f i
  · let p := Nat.find any
    have fall : f (p+1)<f p := Nat.find_spec any
    refine ⟨p,fun i hi => le_of_not_gt (Nat.find_min any hi),?_⟩
    intro i hi
    rcases hi.eq_or_lt with a | a
    · subst i;exact fall.le
    have u := h (↑p+1) (↑i+1) (by omega) (by rw [d];exact sub_neg.mpr fall)
    rw [d] at u
    exact sub_nonpos.mp u
  refine ⟨n,fun i _ => le_of_not_gt (fun u => any ⟨i,u⟩),?_⟩
  intro i hi
  have z := (Valley.hook_bounds n m (i+1)).2
  rw [Nat.choose_eq_zero_of_lt (by omega : n < i+1),Nat.cast_zero] at z
  exact z.trans (Valley.hook_bounds n m i).1

/-- Outside the core, Part III and the size-specific certificates suffice.
For types meeting the core, the extra factors are grouped into Extras and
the subsequent log-concave multipliers. -/
structure Assembly : Prop where
  inputs : ∀ m, ∃ a l u b, Inputs m a l u b
  small : ∀ n m, Valley.Partition n m →
    (¬∃ S, Eligible m S) → Turn (diff (actual n m))
  large : ∀ n m, Valley.Partition n m →
    (∃ S, Eligible m S) → Built m (actual n m)

theorem conditional_result (h : Assembly) : Valley.Problem := by
  intro n m part
  apply fromTurn
  by_cases e : ∃ S, Eligible m S
  · obtain ⟨_,_,_,_,inputs⟩ := h.inputs m
    exact Built.turn inputs (h.large n m part e)
  exact h.small n m part e

#print axioms Extras.turn
#print axioms Built.turn
#print axioms fromTurn
#print axioms conditional_result
end
end CoreStep
