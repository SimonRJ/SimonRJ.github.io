import Ladder
import OddOperator

/-!
Symmetry from a degree-two raising and lowering pair.  No independent
dimension symmetry assumption is needed on the residual graded space.
-/
namespace Ladder
open Module
set_option maxHeartbeats 1200000
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {W : ℤ → Submodule ℚ V} {U D : V →ₗ[ℚ] V} {c : ℤ}

def rise (T : V →ₗ[ℚ] V) : ℕ → V →ₗ[ℚ] V
  | 0 => LinearMap.id
  | n+1 => T.comp (rise T n)

theorem rise_next (T : V →ₗ[ℚ] V) (n : ℕ) (v : V) :
    rise T (n+1) v = T (rise T n v) := rfl

theorem rise_grade (h : Rules W U D c) (i : ℤ) (v : V) (hv : v ∈ W i) (n : ℕ) :
    rise U n v ∈ W (i+2*n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact hv
  | succ n ih =>
    rw [rise_next,show i+2*↑(n+1:ℕ)=i+2*n+2 by omega]
    exact h.up _ _ ih

theorem commutator (h : Rules W U D c) (i : ℤ) (v : V) (hv : v ∈ W i) (n : ℕ) :
    D (rise U (n+1) v) = rise U (n+1) (D v) +
      ((((n:ℤ)+1)*(c-i-n):ℤ) : ℚ) • rise U n v := by
  induction n with
  | zero => simpa [rise] using h.rel i v hv
  | succ n ih =>
    have hh := h.rel _ _ (rise_grade h i v hv (n+1))
    rw [rise_next U (n+1),hh,ih,map_add,map_smul,add_assoc,←rise_next,←rise_next U n v,←add_smul]
    have e : (((n:ℤ)+1)*(c-i-n):ℤ) + (c-(i+2*↑(n+1:ℕ))) =
        ((↑(n+1:ℕ):ℤ)+1)*(c-i-↑(n+1:ℕ)) := by push_cast;ring
    rw [←Int.cast_add,e]

theorem primitive (h : Rules W U D c) (i : ℤ) (v : V) (hv : v ∈ W i)
    (prim : D v=0) (n : ℕ) (hn : (n:ℤ) ≤ c-i) (zero : rise U n v = 0) :
    v=0 := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    have t := commutator h i v hv n
    rw [zero,prim,map_zero,map_zero,zero_add] at t
    have p : (0:ℚ) < ((((n:ℤ)+1)*(c-i-n):ℤ):ℚ) := by
      apply Int.cast_pos.mpr
      exact mul_pos (by omega) (by omega)
    exact ih (by omega) ((smul_eq_zero.mp t.symm).resolve_left p.ne')

theorem injectiveToMirror (h : Rules W U D c) (i : ℤ) (v : V) (hv : v ∈ W i)
    (n : ℕ) (hn : (n:ℤ) = c-i) (zero : rise U n v=0) : v=0 := by
  suffices aux : ∀ b : ℕ, ∀ j : ℤ, j<b → ∀ w ∈ W j, ∀ m : ℕ,
      (m:ℤ) = c-j → rise U m w=0 → w=0 from
    aux (i.toNat+1) i (by omega) v hv n hn zero
  intro b
  induction b with
  | zero =>
    intro j hj w hw _ _ _
    exact h.low _ (by omega) _ hw
  | succ b ih =>
    intro j hj w hw m hm he
    have t := commutator h j w hw m
    rw [show c-j-m=0 by omega,mul_zero,Int.cast_zero,zero_smul,add_zero,
       rise_next U m w,he,map_zero,map_zero] at t
    have z : rise U (m+1+1) (D w)=0 := by rw [rise_next,←t,map_zero]
    have d := ih (j-2) (by omega) _ (h.down j w hw) _ (by omega) z
    exact primitive h j w hw d m hm.le he

variable [FiniteDimensional ℚ V]

theorem toMirror (h : Rules W U D c) (i : ℤ) (hi : i≤c) :
    finrank ℚ (W i) ≤ finrank ℚ (W (2*c-i)) := by
  let n := (c-i).toNat
  have hn : (n:ℤ)=c-i := by unfold n;omega
  have bound : ∀ v ∈ W i, rise U n v ∈ W (2*c-i) := by
    intro v hv
    rw [show 2*c-i=i+2*n by omega]
    exact rise_grade h i v hv n
  let T : W i →ₗ[ℚ] W (2*c-i) :=
    ((rise U n).comp (W i).subtype).codRestrict _ (fun x => bound x x.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := T)
  intro v w eq
  have z : rise U n (v.val-w.val)=0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val eq
  exact Subtype.ext (sub_eq_zero.mp (injectiveToMirror h i _ ((W i).sub_mem v.property w.property) n hn z))

theorem mirror (h : Rules W U D c) (high : ∀ i, 2*c < i → ∀ v ∈ W i, v = (0 : V))
    (i : ℤ) : finrank ℚ (W i) = finrank ℚ (W (2*c-i)) := by
  have below : ∀ j, j ≤ c → finrank ℚ (W j) = finrank ℚ (W (2*c-j)) := by
    intro j hj
    apply le_antisymm (toMirror h j hj)
    have x := toMirror (reversed h high) j hj
    rwa [show 2*c-(2*c-j)=j by omega] at x
  by_cases b : i≤c
  · exact below i b
  have x := below (2*c-i) (by omega)
  rw [show 2*c-(2*c-i)=i by omega] at x
  exact x.symm

theorem centered (h : Rules W U D c)
    (high : ∀ i, 2*c < i → ∀ v ∈ W i, v = (0 : V)) :
    OddLayers.Centered (2*c+1) (fun i => (profile W i : ℤ)) := by
  constructor
  · intro i
    exact Int.ofNat_nonneg _
  · intro i
    unfold profile
    have h1 := mirror h high (i-1)
    have h2 := mirror h high i
    rw [show 2*c+1-i-1=2*c-i by omega,show 2*c+1-i=2*c-(i-1) by omega,←h1,←h2,add_comm]
  · intro i hi
    exact Int.ofNat_le.mpr ((single_peak h (mirror h high) i).1 (by omega))

#print axioms commutator
#print axioms injectiveToMirror
#print axioms mirror
#print axioms centered
end Ladder

namespace OddSelection
open Module OddLayers
set_option maxHeartbeats 1200000

/-- One graded-space realization of the raw layer after removing the two
exterior generators. The remaining character is the Hilbert function of W. -/
def Realized (u : P) (c : ℤ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : FiniteDimensional ℚ V)
    (W : ℤ → Submodule ℚ V) (U D : V →ₗ[ℚ] V),
    Ladder.Rules W U D c ∧
    (∀ i, 2*c < i → ∀ v ∈ W i, v=(0:V)) ∧
    ∀ i, row u i = (finrank ℚ (W i) : ℤ) +
      2*(finrank ℚ (W (i-1)):ℤ)+(finrank ℚ (W (i-2)):ℤ)

theorem Realized.centered {u : P} {c : ℤ} (h : Realized u c) :
    Centered (2*c+1) (hook u) := by
  obtain ⟨V,addV,modV,finiteV,W,U,D,rules,high,rawId⟩ := h
  have eq : hook u = fun i => (Ladder.profile W i:ℤ) := by
    apply unique
    · intro i hi
      have z : ∀ j, j < 0 → finrank ℚ (W j)=0 := by
        intro j hj
        exact Submodule.finrank_eq_zero.mpr ((Submodule.eq_bot_iff _).mpr (rules.low j hj))
      simp only [Ladder.profile,z _ hi,z (i-1) (by omega)]
      simp
    · intro i
      rw [rawId]
      unfold Ladder.profile
      rw [show i-1-1=i-2 by omega]
      omega
  rw [eq]
  exact Ladder.centered rules high

def Operators (k : ℕ) : Prop :=
  ∀ i j, Allowed k i j → ∀ t : ℕ, 0<t →
    ∃ c : ℤ, 2*c+2=((i:ℤ)+j+1)*t ∧ Realized (raw k (seg i j) t) c

theorem Operators.shape {k : ℕ} (ops : Operators k) : IntervalShape k := by
  intro i j ok t ht
  obtain ⟨c,e,h⟩ := ops i j ok t ht
  rw [←e,show 2*c+2-1=2*c+1 by omega]
  exact h.centered

theorem Operators.oddTurn {r k : ℕ} {D : Finset ℕ} {sign : ℕ → ℤ}
    (ops : Operators k) (data : OddEstimate.Data r D sign)
    (hr : r=2*k+1) (hk : 8≤k)
    (a : ℕ → ℤ) (start : a 0 = 0) (outside : ∀ j, 2*k < j → a j = 0)
    (rawId : ∀ j < r, (r:ℤ)*(a (j+1)+a j) = OddEstimate.signed r D sign (j+1))
    (s : ℕ) (hs : 0<s)
    (central : ∀ i : ℕ, r*s ≤ 2*i+s → 2*i ≤ r*s+s →
      operator k a s (↑(i-1 : ℕ))*operator k a s (↑(i+1 : ℕ)) <
      operator k a s i*operator k a s i) :
    Band.Unimodal (fun i => operator k a s i) :=
  OddSelection.oddTurn data hr hk a start outside rawId s hs ops.shape central

#print axioms Realized.centered
#print axioms Operators.shape
#print axioms Operators.oddTurn
end OddSelection
