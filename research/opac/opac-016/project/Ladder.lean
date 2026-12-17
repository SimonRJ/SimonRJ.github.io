import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

namespace Ladder
open Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable (W : ℤ → Submodule ℚ V) (U D : V →ₗ[ℚ] V) (c : ℤ)

structure Rules : Prop where
  low : ∀ i, i < 0 → ∀ v ∈ W i, v = (0 : V)
  up : ∀ i, ∀ v ∈ W i, U v ∈ W (i+2)
  down : ∀ i, ∀ v ∈ W i, D v ∈ W (i-2)
  rel : ∀ i, ∀ v ∈ W i, D (U v) = U (D v) + ((c-i : ℤ) : ℚ) • v

variable {W U D c}
omit [FiniteDimensional ℚ V] in
theorem noNegative (h : Rules W U D c) (i : ℤ) (hi : i < c)
    (v : V) (hv : v ∈ W i) (a : ℚ) (ha : 0 ≤ a)
    (e : D (U v) + a • v = 0) : v = 0 := by
  suffices aux : ∀ n : ℕ, ∀ j : ℤ, j < c → j < n → ∀ w ∈ W j, ∀ b : ℚ, 0 ≤ b →
      D (U w) + b • w = 0 → w = 0 from
    aux (i.toNat+1) i hi (by omega) v hv a ha e
  intro n
  induction n with
  | zero =>
    intro j _ hj w hw _ _ _
    exact h.low j (by omega) w hw
  | succ n ih =>
    intro j hj hn w hw b hb he
    let t : ℚ := ((c-j : ℤ) : ℚ) + b
    have ht : 0 < t := by
      have hp : (0:ℚ) < ((c-j : ℤ) : ℚ) := by exact_mod_cast (show 0 < c-j by omega)
      exact add_pos_of_pos_of_nonneg hp hb
    rw [h.rel j w hw,add_assoc,← add_smul] at he
    have e' : D (U (D w)) + t • D w = 0 := by
      have z := congrArg D he
      rwa [map_add,map_smul,map_zero] at z
    have z := ih (j-2) (by omega) (by omega) _ (h.down j w hw) t ht.le e'
    rw [z,map_zero,zero_add] at he
    exact (smul_eq_zero.mp he).resolve_left ht.ne'

theorem dimension (h : Rules W U D c) (i : ℤ) (hi : i < c) :
    finrank ℚ (W i) ≤ finrank ℚ (W (i+2)) := by
  let T : W i →ₗ[ℚ] W (i+2) :=
    (U.comp (W i).subtype).codRestrict (W (i+2)) (fun x => h.up i x x.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := T)
  intro v w eq
  have z : U (v.val-w.val) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val eq
  exact Subtype.ext (sub_eq_zero.mp (noNegative h i hi _ ((W i).sub_mem v.property w.property)
      0 le_rfl (by rw [z,map_zero,zero_smul,add_zero])))

noncomputable def profile (W : ℤ → Submodule ℚ V) (i : ℤ) :=
  finrank ℚ (W i) + finrank ℚ (W (i-1))

theorem single_peak (h : Rules W U D c)
    (symm : ∀ i, finrank ℚ (W i) = finrank ℚ (W (2*c-i))) (i : ℤ) :
    (i ≤ c → profile W i ≤ profile W (i+1)) ∧
    (c < i → profile W (i+1) ≤ profile W i) := by
  unfold profile
  rw [show i+1-1=i by omega]
  constructor
  · intro hi
    have z := dimension h (i-1) (by omega)
    rw [show i-1+2=i+1 by omega] at z
    omega
  · intro hi
    have z := dimension h (2*c-(i+1)) (by omega)
    rw [show 2*c-(i+1)+2=2*c-(i-1) by omega,← symm,← symm] at z
    omega
#print axioms single_peak

omit [FiniteDimensional ℚ V] in
theorem reversed (h : Rules W U D c)
    (high : ∀ i, 2*c < i → ∀ v ∈ W i, v = (0 : V)) :
    Rules (fun i => W (2*c-i)) D U c where
  low i hi v hv := high _ (by omega) v hv
  up i v hv := by
    rw [show 2*c-(i+2) = 2*c-i-2 by omega]
    exact h.down _ _ hv
  down i v hv := by
    rw [show 2*c-(i-2) = 2*c-i+2 by omega]
    exact h.up _ _ hv
  rel i v hv := by
    rw [h.rel _ v hv,add_assoc,← add_smul,show ((c-(2*c-i):ℤ):ℚ) + ((c-i:ℤ):ℚ) = 0 by
      exact_mod_cast (show c-(2*c-i)+(c-i)=0 by omega),zero_smul,add_zero]

theorem peak_bounded (h : Rules W U D c)
    (high : ∀ i, 2*c < i → ∀ v ∈ W i, v = (0 : V)) (i : ℤ) :
    (i ≤ c → profile W i ≤ profile W (i+1)) ∧
    (c < i → profile W (i+1) ≤ profile W i) := by
  unfold profile
  rw [show i+1-1=i by omega]
  constructor
  · intro hi
    have z := dimension h (i-1) (by omega)
    rw [show i-1+2=i+1 by omega] at z
    omega
  · intro hi
    have z := dimension (reversed h high) (2*c-(i+1)) (by omega)
    rw [show 2*c-(2*c-(i+1)+2)=i-1 by omega, show 2*c-(2*c-(i+1))=i+1 by omega] at z
    omega
#print axioms peak_bounded
end Ladder
