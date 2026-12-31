import SignCharacter
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The cycles of a permutation as a quotient

The points of `Fin n` are cut into the cycles of a permutation. The length of a cycle
is the minimal period of its points, and the number of cycles of length `k` is the
multiplicity of `k` in the cycle type.
-/
noncomputable section
open Equiv Equiv.Perm Function OPAC038 OPAC038.SignCharacter
open scoped Classical
namespace SignLaws.Wreath

variable {n : ℕ}

/-- The length of the cycle through a point. -/
def len (σ : Perm (Fin n)) (i : Fin n) : ℕ := minimalPeriod σ i

/-- The cycles. -/
def Cyc (σ : Perm (Fin n)) := Quotient (SameCycle.setoid σ)

instance (σ : Perm (Fin n)) : Fintype (Cyc σ) := by unfold Cyc; infer_instance

def cyc (σ : Perm (Fin n)) (i : Fin n) : Cyc σ := Quotient.mk (SameCycle.setoid σ) i

theorem cyc_eq {σ : Perm (Fin n)} {i j : Fin n} : cyc σ i = cyc σ j ↔ SameCycle σ i j :=
  Quotient.eq (r := SameCycle.setoid σ)

def base {σ : Perm (Fin n)} (q : Cyc σ) : Fin n := Quotient.out q

theorem cyc_base {σ : Perm (Fin n)} (q : Cyc σ) : cyc σ (base q) = q := Quotient.out_eq q

variable (σ : Perm (Fin n))

theorem iter (k : ℕ) (i : Fin n) : (σ^k) i = σ^[k] i := by
  rw [Equiv.Perm.iterate_eq_pow]

theorem mem_periodic (i : Fin n) : i ∈ periodicPts σ := by
  refine ⟨orderOf σ,orderOf_pos σ,?_⟩
  change σ^[orderOf σ] i = i
  rw [← iter,pow_orderOf_eq_one]; rfl

theorem len_pos (i : Fin n) : 0 < len σ i := minimalPeriod_pos_of_mem_periodicPts (mem_periodic σ i)

theorem pow_eq_iff {i : Fin n} {a b : ℕ} : (σ^a) i = (σ^b) i ↔ a ≡ b [MOD len σ i] := by
  have m (c : ℕ) : (σ^c) i = σ^[c % len σ i] i := by
    rw [iter,len,iterate_mod_minimalPeriod_eq]
  rw [m a,m b]
  exact iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ (len_pos σ i))
    (Nat.mod_lt _ (len_pos σ i))

theorem len_same {i j : Fin n} (h : SameCycle σ i j) : len σ i = len σ j := by
  obtain ⟨k,_,hk⟩ := h.exists_pow_eq''
  rw [← hk.2,iter]
  exact (minimalPeriod_apply_iterate (mem_periodic σ i) k).symm

variable {σ}

def size (q : Cyc σ) : ℕ := len σ (base q)

theorem size_cyc (i : Fin n) : size (cyc σ i) = len σ i :=
  len_same σ (cyc_eq.mp (cyc_base (cyc σ i)))

theorem size_pos (q : Cyc σ) : 0 < size q := len_pos σ _

theorem cyc_pow (q : Cyc σ) (j : ℕ) : cyc σ ((σ^j) (base q)) = q := by
  rw [← cyc_base q]
  apply cyc_eq.mpr
  rw [cyc_base]
  exact (SameCycle.symm ⟨(j:ℤ),by rw [zpow_natCast]⟩)

/-- A cycle and a position on it determine a point. -/
def points (σ : Perm (Fin n)) : ((q : Cyc σ) × Fin (size q)) ≃ Fin n := by
  refine Equiv.ofBijective (fun x => (σ^(x.2:ℕ)) (base x.1)) ⟨?_,?_⟩
  · rintro ⟨q,a⟩ ⟨r,b⟩ h
    dsimp only at h
    have e : q = r := by rw [← cyc_pow q a,h,cyc_pow]
    subst e
    have := (pow_eq_iff σ).mp h
    have := Nat.ModEq.eq_of_lt_of_lt this a.2 b.2
    rw [Fin.ext this]
  · intro i
    have s : SameCycle σ (base (cyc σ i)) i := cyc_eq.mp (cyc_base _)
    obtain ⟨k,_,hk⟩ := s.exists_pow_eq''
    refine ⟨⟨cyc σ i,⟨k % size (cyc σ i),Nat.mod_lt _ (size_pos _)⟩⟩,?_⟩
    exact ((pow_eq_iff σ).mpr (Nat.mod_modEq _ _)).trans hk.2

theorem points_apply (q : Cyc σ) (a : Fin (size q)) :
    points σ ⟨q,a⟩ = (σ^(a:ℕ)) (base q) := rfl

/-- The position of a point on its cycle. -/
def pos (i : Fin n) : ℕ := ((points σ).symm i).2

theorem pos_spec (i : Fin n) : (σ^(pos (σ:=σ) i)) (base (cyc σ i)) = i := by
  have h := (points σ).apply_symm_apply i
  rcases e : (points σ).symm i with ⟨q,a⟩
  rw [e,points_apply] at h
  have c : cyc σ i = q := by rw [← h,cyc_pow]
  unfold pos
  rw [e,c]
  exact h

theorem point_count (P : Cyc σ → Prop) (k : ℕ) (hP : ∀ q, P q → size q = k) :
    Nat.card {i : Fin n // P (cyc σ i)} = Nat.card {q : Cyc σ // P q} * k := by
  have e : {i : Fin n // P (cyc σ i)} ≃ {q : Cyc σ // P q} × Fin k :=
    calc
      _ ≃ {x : (q : Cyc σ) × Fin (size q) // P x.1} :=
        ((points σ).subtypeEquiv fun x => by
          obtain ⟨q,a⟩ := x
          rw [points_apply,cyc_pow]).symm
      _ ≃ (q : {q : Cyc σ // P q}) × Fin (size q.1) :=
        ⟨fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩,fun x => ⟨⟨x.1.1,x.2⟩,x.1.2⟩,fun _ => rfl,fun _ => rfl⟩
      _ ≃ (_ : {q : Cyc σ // P q}) × Fin k :=
        Equiv.sigmaCongrRight fun q => finCongr (hP _ q.2)
      _ ≃ _ := Equiv.sigmaEquivProd _ _
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin k),Fintype.card_fin]

theorem len_one {i : Fin n} : len σ i = 1 ↔ σ i = i := minimalPeriod_eq_one_iff_isFixedPt

theorem len_cycleOf {i : Fin n} (h : σ i ≠ i) : len σ i = (σ.cycleOf i).support.card := by
  have c := isCycle_cycleOf σ h
  rw [← c.orderOf]
  apply Nat.dvd_antisymm
  · rw [len,← isPeriodicPt_iff_minimalPeriod_dvd]
    change σ^[_] i = i
    rw [← iter,← cycleOf_pow_apply_self,pow_orderOf_eq_one]; rfl
  · rw [orderOf_dvd_iff_pow_eq_one,c.pow_eq_one_iff]
    refine ⟨i,by rwa [cycleOf_apply_self],?_⟩
    rw [cycleOf_pow_apply_self,iter]
    exact iterate_minimalPeriod

theorem cycle_points {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {i : Fin n // len σ i = k} = σ.cycleType.count k * k := by
  have t : σ.cycleType.count k =
      (σ.cycleFactorsFinset.filter fun c => c.support.card = k).card := by
    rw [cycleType_def,Multiset.count_map]
    simp only [eq_comm,Function.comp]
    rfl
  rw [t,Fintype.card_subtype]
  have d : (Finset.univ.filter fun i => len σ i = k) =
      (σ.cycleFactorsFinset.filter fun c => c.support.card = k).biUnion fun c => c.support := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion]
    constructor
    · intro h
      have ne : σ i ≠ i := fun e => by rw [len_one.mpr e] at h; omega
      exact ⟨σ.cycleOf i,⟨cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr ne),
        by rw [← len_cycleOf ne,h]⟩,by rw [Equiv.Perm.mem_support,cycleOf_apply_self]; exact ne⟩
    · rintro ⟨c,⟨hc,h⟩,hi⟩
      have e := cycle_is_cycleOf hi hc
      have ne : σ i ≠ i := by
        have := Equiv.Perm.mem_support.mp hi
        rw [e,cycleOf_apply_self] at this
        exact this
      rw [len_cycleOf ne,← e,h]
  rw [d,Finset.card_biUnion]
  · rw [Finset.sum_const_nat (m:=k)]
    intro c hc
    exact (Finset.mem_filter.mp hc).2
  · intro a ha b hb ne
    exact (cycleFactorsFinset_pairwise_disjoint σ (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 ne).disjoint_support

/-- The multiplicity of `k` in the cycle type is the number of cycles of length `k`. -/
theorem profile_cycles (σ : Perm (Fin n)) (k : ℕ) :
    profile σ k = Fintype.card {q : Cyc σ // size q = k} := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have : IsEmpty {q : Cyc σ // size q = 0} := ⟨fun q => (size_pos q.1).ne' q.2⟩
    rw [Fintype.card_eq_zero]
    exact Multiset.count_eq_zero.mpr fun h => (σ.partition.parts_pos h).ne' rfl
  have c := point_count (σ:=σ) (fun q => size q = k) k fun _ h => h
  simp only [size_cyc] at c
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at c
  apply Nat.eq_of_mul_eq_mul_right hk
  rw [← c]
  unfold profile
  rw [parts_partition,Multiset.count_add,Multiset.count_replicate,Fintype.card_fin]
  by_cases one : k = 1
  · subst one
    have z : σ.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr fun h =>
      absurd (two_le_of_mem_cycleType h) (by decide)
    rw [z,zero_add,if_pos rfl,mul_one,Fintype.card_subtype]
    have e : (Finset.univ.filter fun i => len σ i = 1) = σ.supportᶜ := by
      ext i
      simp [len_one]
    rw [e,Finset.card_compl,Fintype.card_fin]
  · rw [if_neg (fun h => one h.symm),add_zero]
    exact (cycle_points (by omega)).symm

end SignLaws.Wreath
