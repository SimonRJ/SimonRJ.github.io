import Hopkins.Standard
import AllParityBalance
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Counting conjugacy classes

The classes of permutations without a cycle of length two form a vanishing
share. This covers the classes that split in the alternating group. Outside of
them every class of even permutations is a single class of the alternating
group.
-/
noncomputable section
open Equiv Equiv.Perm Filter Topology OPAC038 OPAC038.Limit OPAC038.SignCharacter Hopkins.Zeros
open OPAC038.CycleWeights
namespace SignLaws

variable {n : ℕ}

instance classes_finite (n : ℕ) : Finite (Classes n) := Parity.classes_finite n

def noTwo (n : ℕ) : ℕ := Nat.card {C : Classes n // profile (representative C) 2 = 0}

theorem noTwo_eq (n : ℕ) : noTwo n = (avoidSet n 1 1).card := by
  classical
  have he := count_classes n (fun f => decide (f 2 = 0))
  simp only [decide_eq_true_eq] at he
  unfold noTwo
  rw [he,← List.toFinset_card_of_nodup ((Singletons.columns_nd n).filter _)]
  congr 1
  ext f
  simp [avoidSet,avoids,rows]

theorem noTwo_limit :
    Tendsto (fun n => (noTwo n:ℝ)/Nat.card (Classes n)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ => (((fun _ => 2 : ℕ → ℕ) n : ℕ):ℝ)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (partition_ratio h2)
  rw [mul_zero,neg_zero,Real.exp_zero,sub_self] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have r := omit_rec (n:=n) (a:=1) (m:=0) (by omega)
  rw [omit_base,omit_base] at r
  have hp := positive_p n
  rw [total_eq,noTwo_eq,eq_div_iff hp.ne',sub_mul,one_mul,div_mul_cancel₀ _ hp.ne',
    sub_eq_iff_eq_add]
  exact_mod_cast r.symm

theorem distinct_le (n : ℕ) : Parity.q n ≤ noTwo n :=
  Nat.card_le_card_of_injective (fun C => ⟨C.1,(C.2 1 one_pos).2⟩)
    (fun C D h => Subtype.ext (Subtype.mk.inj h))

/-- For large `n` at least a quarter of all classes is odd. -/
theorem many_odd : ∀ᶠ n in atTop,
    (Nat.card (Classes n):ℝ) ≤ 4 * Nat.card {C : Classes n // Parity.oddClass C} := by
  filter_upwards [noTwo_limit.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n h
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk 1⟩
  have pos : (0:ℝ) < Nat.card (Classes n) := by exact_mod_cast Nat.card_pos
  rw [div_lt_iff₀ pos] at h
  have c : (2:ℝ) * Nat.card {C : Classes n // Parity.oddClass C} + Parity.q n =
      Nat.card (Classes n) := by exact_mod_cast Parity.count_odd n
  have d : (Parity.q n:ℝ) ≤ noTwo n := by exact_mod_cast distinct_le n
  linarith

/-! ### From the alternating group to the symmetric group -/

abbrev Alt (n : ℕ) := alternatingGroup (Fin n)
abbrev AltClasses (n : ℕ) := ConjClasses (Alt n)

instance alt_finite (n : ℕ) : Finite (AltClasses n) :=
  Finite.of_surjective _ ConjClasses.mk_surjective

/-- The class of the symmetric group that contains a class of the alternating group. -/
def full (D : AltClasses n) : Classes n := ConjClasses.map (alternatingGroup (Fin n)).subtype D

theorem full_mk (a : Alt n) : full (ConjClasses.mk a) = ConjClasses.mk (a : Perm (Fin n)) := rfl

theorem alt_conj {a b : Alt n} {c : Perm (Fin n)} (hc : sign c = 1)
    (h : c * (a : Perm (Fin n)) * c⁻¹ = b) : ConjClasses.mk a = ConjClasses.mk b := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  exact isConj_iff.mpr ⟨⟨c,mem_alternatingGroup.mpr hc⟩,Subtype.ext h⟩

/-- Conjugation of an even permutation by a fixed permutation. -/
def moved (τ : Perm (Fin n)) (a : Alt n) : Alt n :=
  ⟨τ * a * τ⁻¹,mem_alternatingGroup.mpr (by
    rw [map_mul,map_mul,mem_alternatingGroup.mp a.2,mul_one,map_inv,mul_inv_cancel])⟩

/-- At most two classes of the alternating group lie in one class of the symmetric group. -/
theorem two_classes {τ : Perm (Fin n)} (hτ : sign τ = -1) {a b : Alt n}
    (h : full (ConjClasses.mk b) = full (ConjClasses.mk a)) :
    ConjClasses.mk b = ConjClasses.mk a ∨ ConjClasses.mk b = ConjClasses.mk (moved τ a) := by
  rw [full_mk,full_mk] at h
  obtain ⟨c,hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
  rcases Int.units_eq_one_or (sign c) with s|s
  · exact .inl (alt_conj s hc).symm
  · right
    refine (alt_conj (c:=c*τ⁻¹) (by rw [map_mul,map_inv,s,hτ]; decide) ?_).symm
    rw [← hc]
    show c * τ⁻¹ * (τ * a * τ⁻¹) * (c*τ⁻¹)⁻¹ = _
    group

theorem card_over {τ : Perm (Fin n)} (hτ : sign τ = -1) (B : Classes n → Prop) :
    Nat.card {D : AltClasses n // B (full D)} ≤ 2 * Nat.card {C : Classes n // B C} := by
  classical
  letI := Fintype.ofFinite (AltClasses n)
  letI := Fintype.ofFinite (Classes n)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Fintype.card_subtype]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=full)
  · intro D hD
    simpa using hD
  · intro C _
    by_cases he : ({D ∈ Finset.univ.filter (fun D : AltClasses n => B (full D)) |
        full D = C} : Finset (AltClasses n)) = ∅
    · rw [he]; simp
    obtain ⟨D,hD⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨a,rfl⟩ := ConjClasses.mk_surjective D
    have hC := (Finset.mem_filter.mp hD).2
    refine (Finset.card_le_card (t:={ConjClasses.mk a,ConjClasses.mk (moved τ a)}) ?_).trans
      Finset.card_le_two
    intro E hE
    obtain ⟨b,rfl⟩ := ConjClasses.mk_surjective E
    have hb := (Finset.mem_filter.mp hE).2
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact two_classes hτ (hb.trans hC.symm)

/-- The alternating group has at least half as many classes as the symmetric group. -/
theorem alt_many (n : ℕ) : Nat.card (Classes n) ≤ 2 * Nat.card (AltClasses n) := by
  have e : Nat.card {C : Classes n // ¬ Parity.oddClass C} ≤ Nat.card (AltClasses n) := by
    have even : ∀ C : {C : Classes n // ¬ Parity.oddClass C},
        representative C.1 ∈ alternatingGroup (Fin n) := by
      intro C
      rcases Int.units_eq_one_or (sign (representative C.1)) with h|h
      · exact mem_alternatingGroup.mpr h
      · exact absurd (by unfold Parity.oddClass; rw [h]; decide) C.2
    apply Nat.card_le_card_of_injective
      (fun C => (ConjClasses.mk ⟨representative C.1,even C⟩ : AltClasses n))
    intro C D h
    have := congrArg full h
    simp only [full_mk,mk_repr] at this
    exact Subtype.ext this
  have s : Nat.card (Classes n) = Nat.card {C : Classes n // Parity.oddClass C} +
      Nat.card {C : Classes n // ¬ Parity.oddClass C} := by
    classical
    letI := Fintype.ofFinite (Classes n)
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (@Parity.oddClass n)
    omega
  have c := Parity.count_odd n
  omega

/-- An even permutation with a cycle of length two commutes with an odd one. -/
theorem odd_commuting {g : Perm (Fin n)} (h : profile g 2 ≠ 0) :
    ∃ c, sign c = -1 ∧ c * g * c⁻¹ = g := by
  by_contra! hn
  have le : Subgroup.centralizer {g} ≤ alternatingGroup (Fin n) := by
    intro c hc
    rcases Int.units_eq_one_or (sign c) with s|s
    · exact mem_alternatingGroup.mpr s
    · refine absurd ?_ (hn c s)
      rw [Subgroup.mem_centralizer_singleton_iff] at hc
      rw [hc,mul_inv_cancel_right]
  have mem : 2 ∈ g.cycleType := by
    have hp : 2 ∈ g.partition.parts := Multiset.count_ne_zero.mp h
    rw [parts_partition,Multiset.mem_add] at hp
    exact hp.resolve_right fun hr => by
      have := Multiset.eq_of_mem_replicate hr
      omega
  exact absurd (OnCycleFactors.odd_of_centralizer_le_alternatingGroup le 2 mem) (by decide)

end SignLaws
