import SignLaws.FixShare
import SignLaws.LongColumn

/-!
# Columns with a fixed long part

Theorem 1.3(ii): the shares of the signs in the columns `(ρ,1^(n-|ρ|))` for a fixed partition `ρ`.
-/
noncomputable section
open Finset Equiv Filter Topology MeasureTheory
open scoped Nat
namespace SignLaws
namespace Fix
open OPAC038 FrobeniusPoly Fermion SignCharacter SignLaws.Long

variable {r : ℕ}

/-- The bead sets correspond to the irreducible characters. -/
theorem irr_chi (r : ℕ) : ∃ Φ : {B // B ∈ beads (r+1) (r+1)} ≃ {χ // χ ∈ Irr (Perm (Fin (r+1)))},
    ∀ (B : {B // B ∈ beads (r+1) (r+1)}) (g : Perm (Fin (r+1))),
      (Φ B).1 g = (chi (r+1) (vec B.1 (mem_beads.mp B.2).1) (profile g) : ℂ) := by
  have hn : 0 < r+1 := r.succ_pos
  let f : {B // B ∈ beads (r+1) (r+1)} → {χ // χ ∈ Irr (Perm (Fin (r+1)))} :=
    fun B => ⟨_,chi_irr hn B.2⟩
  have inj : Function.Injective f := by
    intro B C e
    apply Subtype.ext
    apply chi_distinct hn B.2 C.2
    intro g
    have := congrFun (congrArg Subtype.val e) g
    exact Int.cast_injective this
  obtain ⟨fin,le⟩ := irr_le (G:=Perm (Fin (r+1)))
  have same : Nat.card {B // B ∈ beads (r+1) (r+1)} = Nat.card (ConjClasses (Perm (Fin (r+1)))) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,beads_count le_rfl]
    exact (OPAC038.Limit.total_eq (r+1)).symm
  have bij : Function.Bijective f := by
    letI := Fintype.ofFinite {χ // χ ∈ Irr (Perm (Fin (r+1)))}
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,?_⟩
    have g := Nat.card_le_card_of_injective f inj
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    omega
  exact ⟨Equiv.ofBijective f bij,fun _ _ => rfl⟩

theorem cyc_prod (m : ℕ) (ρ : List ℕ) : cyc r m ρ = vandermonde r*powers r 1^m*(ρ.map (powers r)).prod := by
  induction ρ with
  | nil => simp [cyc]
  | cons k ρ ih => rw [cyc,ih,List.map_cons,List.prod_cons]; ring

theorem cycles_prod (ρ : List ℕ) (f : ℕ → ℕ) (M : ℕ) (h : ∀ k ∈ ρ, 2 ≤ k ∧ k < M+2)
    (hf : ∀ i, 2 ≤ i → f i = ρ.count i) : cycles r f M = (ρ.map (powers r)).prod := by
  unfold cycles
  have e : ((List.range M).map fun i => powers r (i+2)^f (i+2)).prod =
      ∏ i ∈ range M, powers r (i+2)^ρ.count (i+2) := by
    rw [prod_congr rfl fun i _ => by rw [← hf (i+2) (by omega)]]
    rfl
  rw [e]
  clear e hf
  induction ρ with
  | nil => simp
  | cons k ρ ih =>
    have hk := h k List.mem_cons_self
    rw [List.map_cons,List.prod_cons,← ih fun l hl => h l (List.mem_cons_of_mem _ hl)]
    have : ∀ i ∈ range M, powers r (i+2)^(k::ρ).count (i+2) =
        (if i = k-2 then powers r k else 1)*powers r (i+2)^ρ.count (i+2) := fun i _ => by
      rw [List.count_cons]
      by_cases c : i = k-2
      · have : k = i+2 := by omega
        subst this
        rw [if_pos c]; simp [pow_succ,mul_comm]
      · have : ¬ k = i+2 := by omega
        rw [if_neg c]; simp [this]
    rw [prod_congr rfl this,prod_mul_distrib,prod_ite_eq',if_pos (mem_range.mpr (by omega))]

theorem profile_fix {n : ℕ} {ρ : List ℕ} (h2 : ∀ k ∈ ρ, 2 ≤ k) {g : Perm (Fin n)}
    (h : g.cycleType = ρ) : ρ.sum ≤ n ∧ profile g 1 = n-ρ.sum ∧ ∀ i, 2 ≤ i → profile g i = ρ.count i := by
  have s : g.support.card = ρ.sum := by rw [← g.sum_cycleType,h]; simp
  have le : ρ.sum ≤ n := by
    have := card_le_univ g.support
    rwa [s,Fintype.card_fin] at this
  have p (i : ℕ) : profile g i = ρ.count i + if 1 = i then n-ρ.sum else 0 := by
    unfold SignCharacter.profile
    rw [Perm.parts_partition,h,s,Fintype.card_fin,Multiset.count_add,Multiset.count_replicate,
      Multiset.coe_count]
  refine ⟨le,?_,fun i hi => ?_⟩
  · rw [p,if_pos rfl,List.count_eq_zero_of_not_mem fun c => by have := h2 1 c; omega,zero_add]
  · rw [p,if_neg (by omega),add_zero]

/-- The value of a character is a positive multiple of the value of the beads. -/
theorem chi_fix {ρ : List ℕ} (h2 : ∀ k ∈ ρ, 2 ≤ k) {g : Perm (Fin (r+1))} (h : g.cycleType = ρ)
    {B : Finset ℕ} (hB : B ∈ beads (r+1) (r+1)) : ∃ c : ℝ, 0 < c ∧
    (chi (r+1) (vec B (mem_beads.mp hB).1) (profile g) : ℝ) = c*tv ρ (r+1,B) := by
  obtain ⟨le,p1,p2⟩ := profile_fix h2 h
  obtain ⟨c,s⟩ := mem_beads.mp hB
  set m := r+1-ρ.sum
  have small : ∀ k ∈ ρ, k ≤ r+1 := fun k hk => (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk).trans le
  have e1 : chi (r+1) (vec B c) (profile g) = cyc r m ρ (vec B c) := by
    unfold chi
    rw [cyc_prod,cycleProduct,p1,cycles_prod ρ _ _ (fun k hk => ⟨h2 k hk,by have := small k hk; omega⟩) p2]
    congr 1; ring
  have total : ∑ i, order B c i = ρ.sum + m + ∑ i : Fin (r+1), i.val := by
    rw [order_sum B c (fun x => x),s,Long.stair,Fin.sum_univ_eq_sum_range (fun i => i)]; omega
  have inj := (order_anti B c).injective
  have t := coefficient m ρ (order B c) inj total
  rw [val_eq ρ (fun k hk => by have := h2 k hk; omega) _ inj] at t
  refine ⟨((factor B c m : ℚ):ℝ),by exact_mod_cast factor_pos B c m,?_⟩
  have v : ((MvPolynomial.eval (pm (order B c)) (pol ρ) : ℚ):ℝ) = tv ρ (r+1,B) := by
    have a : ((MvPolynomial.eval (pm (order B c)) (pol ρ) : ℚ):ℝ) =
        MvPolynomial.aeval (fun l => ((pm (order B c) l : ℚ):ℝ)) (pol ρ) := by
      have := MvPolynomial.aeval_algebraMap_apply ℝ (pm (order B c)) (pol ρ)
      simp only [eq_ratCast] at this
      rw [← MvPolynomial.coe_aeval_eq_eval]
      exact this.symm
    rw [a]
    unfold tv ev
    congr 2
    funext l
    unfold pm ps site
    push_cast
    unfold pl
    congr 1
    · rw [← order_sum B c fun x => ((x:ℝ)-((r:ℝ)+1)+1/2)^l]
      exact sum_congr rfl fun i _ => by push_cast; ring
    · rw [← Fin.sum_univ_eq_sum_range fun x => ((x:ℝ)-((r:ℝ)+1)+1/2)^l]
      exact sum_congr rfl fun i _ => by push_cast; ring
  rw [e1,← v]
  have t' := congrArg (Rat.cast (K:=ℝ)) t
  rw [Rat.cast_intCast] at t'
  refine t'.trans ?_
  rw [← Rat.cast_mul]
  congr 1
  unfold nor factor
  ring

theorem fix_transfer {n : ℕ} (hn : 0 < n) {ρ : List ℕ} (h2 : ∀ k ∈ ρ, 2 ≤ k) {g : Perm (Fin n)}
    (h : g.cycleType = ρ) (P : ℂ → Prop) (Q : ℝ → Prop)
    (hPQ : ∀ c x : ℝ, 0 < c → (P ((c*x : ℝ):ℂ) ↔ Q x)) :
    (Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ P (χ g)} : ℝ)/Nat.card {χ // χ ∈ Irr (Perm (Fin n))} =
      sh n fun B => Q (tv ρ (n,B)) := by
  classical
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  obtain ⟨Φ,hΦ⟩ := irr_chi r
  rw [sh_eq]
  congr 2
  · symm
    rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    refine Nat.card_congr ?_
    refine (Equiv.subtypeEquivRight fun B => mem_filter).trans ?_
    refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun B => B ∈ beads (r+1) (r+1))
      (fun B => Q (tv ρ (r+1,B)))).symm.trans ?_
    refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun χ => χ ∈ Irr (Perm (Fin (r+1)))) (fun χ => P (χ g)))
    refine Φ.subtypeEquiv fun B => ?_
    obtain ⟨c,c0,e⟩ := chi_fix h2 h B.2
    rw [hΦ B g,← Complex.ofReal_intCast,e]
    exact (hPQ c _ c0).symm
  · rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
    exact (Nat.card_congr Φ).symm

end Fix

/-- **Theorem 1.3(ii).** Let `ρ` be a fixed list of numbers `≥ 2`, and let `G k`, for the even
parts `k` of `ρ`, be jointly normal variables with mean zero and the covariances `Fix.cov`. Let `ν` be the
probability that the product of the `G k` over the even parts of `ρ` is negative. For large `n`
and every permutation `g` of `n` letters with the cycles `ρ` and fixed points, the shares of the
irreducible characters that are positive, negative and zero at `g` are close to `1 - ν`, `ν` and `0`. -/
theorem short_columns (ρ : List ℕ) (h2 : ∀ k ∈ ρ, 2 ≤ k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → ℝ} (J : Fix.Joint P G (ρ.toFinset.filter Even))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ g : Perm (Fin n), g.cycleType = ρ →
    |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ 0 < (χ g).re} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} -
        (1 - (P {ω | ((ρ.filter fun k => decide (Even k)).map fun k => G k ω).prod < 0}).toReal)| < ε ∧
    |(Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ (χ g).re < 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} -
        (P {ω | ((ρ.filter fun k => decide (Even k)).map fun k => G k ω).prod < 0}).toReal| < ε ∧
    (Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ χ g = 0} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} < ε := by
  have h := Fix.shares ρ (fun k hk => by have := h2 k hk; omega) J hε
  filter_upwards [h,eventually_gt_atTop 0] with n h hn g hg
  have t1 := Fix.fix_transfer hn h2 hg (fun z => 0 < z.re) (fun x => 0 < x) fun c x c0 => by
    beta_reduce; rw [Complex.ofReal_re]; exact mul_pos_iff_of_pos_left c0
  have t2 := Fix.fix_transfer hn h2 hg (fun z => z.re < 0) (fun x => x < 0) fun c x c0 => by
    beta_reduce; rw [Complex.ofReal_re]
    exact ⟨fun h => by_contra fun k => absurd h (not_lt.mpr (mul_nonneg c0.le (not_lt.mp k))),
      mul_neg_of_pos_of_neg c0⟩
  have t3 := Fix.fix_transfer hn h2 hg (fun z => z = 0) (fun x => x = 0) fun c x c0 => by
    beta_reduce; rw [Complex.ofReal_eq_zero,mul_eq_zero,or_iff_right c0.ne']
  beta_reduce at t1 t2 t3
  rw [t1,t2,t3]
  exact h

/-- If all parts of `ρ` are odd, almost all irreducible characters are positive at `g`. -/
theorem odd_short_columns (ρ : List ℕ) (h2 : ∀ k ∈ ρ, 2 ≤ k) (ho : ∀ k ∈ ρ, Odd k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : Perm (Fin n), g.cycleType = ρ →
    1 - ε < (Nat.card {χ // χ ∈ Irr (Perm (Fin n)) ∧ 0 < (χ g).re} : ℝ) /
        Nat.card {χ // χ ∈ Irr (Perm (Fin n))} := by
  obtain ⟨P,G,hP,J⟩ := Fix.joint_exists (ρ.toFinset.filter Even)
  filter_upwards [short_columns ρ h2 J hε] with n h g hg
  have e : (ρ.filter fun k => decide (Even k)) = [] :=
    List.filter_eq_nil_iff.mpr fun k hk => by simpa using ho k hk
  have := (h g hg).1
  rw [e] at this
  have z : {ω | ((([] : List ℕ).map fun k => G k ω).prod < 0)} = ∅ := by
    ext ω; simp [zero_le_one]
  rw [z,measure_empty] at this
  have := (abs_lt.mp this).1
  simp only [ENNReal.toReal_zero,sub_zero] at this
  linarith

end SignLaws
