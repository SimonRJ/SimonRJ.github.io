import RootPolytopeProjections.DeletedSimpleRoot
import RootPolytopeProjections.OrbitAverage
import RootPolytopeProjections.ParabolicWeyl

/-!
# Weyl actions on a maximal-parabolic simple-root subspace

The action is obtained by restricting the ambient Weyl representation to the
span of all simple roots except the deleted root.  No subsystem theorem is
imported as a premise.
-/

namespace RootPolytopeProjections

open Module Set
open scoped InnerProductSpace

variable {ι E : Type*}
  [Fintype ι]
  [Nonempty ι]
  [DecidableEq ι]
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

noncomputable def EuclideanRootSystem.deletedWeylSubgroup
    (α : b.support) : Subgroup Φ.pairing.weylGroup :=
  Subgroup.closure (Set.range fun j : Φ.deletedIndex b α =>
    RootPairing.weylGroup.ofIdx Φ.pairing (j : b.support))

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.reflection_mem_deletedSubspace
    (α : b.support) (j : Φ.deletedIndex b α)
    {x : E} (hx : x ∈ Φ.deletedSubspace b α) :
    Φ.pairing.reflection (j : b.support) x ∈ Φ.deletedSubspace b α := by
  let U := Φ.deletedSubspace b α
  have hj : Φ.pairing.root (j : b.support) ∈ U :=
    Submodule.subset_span (Set.mem_range_self j)
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [Φ.pairing.reflection_apply]
      exact U.sub_mem (Submodule.subset_span (Set.mem_range_self k))
        (U.smul_mem _ hj)
  | zero => simp
  | add x y hx hy hx' hy' =>
      rw [map_add]
      exact U.add_mem hx' hy'
  | smul c x hx hx' =>
      rw [map_smul]
      exact U.smul_mem c hx'

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedWeyl_smul_mem
    (α : b.support) (g : Φ.deletedWeylSubgroup b α)
    {x : E} (hx : x ∈ Φ.deletedSubspace b α) :
    (g : Φ.pairing.weylGroup) • x ∈ Φ.deletedSubspace b α := by
  rcases g with ⟨g, hg⟩
  induction hg using Subgroup.closure_induction'' generalizing x with
  | one => simpa using hx
  | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      simpa only [RootPairing.weylGroup.ofIdx_smul,
        RootPairing.Equiv.reflection_smul] using
        Φ.reflection_mem_deletedSubspace b α j hx
  | inv_mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      change (RootPairing.Equiv.reflection Φ.pairing (j : b.support))⁻¹ • x ∈
        Φ.deletedSubspace b α
      rw [RootPairing.Equiv.reflection_inv,
        RootPairing.Equiv.reflection_smul]
      exact Φ.reflection_mem_deletedSubspace b α j hx
  | mul w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
      change (w₁ : Φ.pairing.Aut) • ((w₂ : Φ.pairing.Aut) • x) ∈
        Φ.deletedSubspace b α
      exact ih₁ (ih₂ hx)

noncomputable def EuclideanRootSystem.deletedRootRep
    (α : b.support) :
    Representation ℝ (Φ.deletedWeylSubgroup b α) (Φ.deletedSubspace b α) :=
  let ρ := Φ.pairing.weylGroupRootRep.comp (Φ.deletedWeylSubgroup b α).subtype
  Representation.subrepresentation ρ (Φ.deletedSubspace b α)
    (fun g _x hx => Φ.deletedWeyl_smul_mem b α g hx)

noncomputable def EuclideanRootSystem.deletedWeylOfIdx
    (α : b.support) (j : Φ.deletedIndex b α) :
    Φ.deletedWeylSubgroup b α :=
  ⟨RootPairing.weylGroup.ofIdx Φ.pairing (j : b.support),
    Subgroup.subset_closure (Set.mem_range_self j)⟩

noncomputable def EuclideanRootSystem.deletedParabolicWeylSubgroup
    (α : b.support) (i : Φ.deletedIndex b α) :
    Subgroup (Φ.deletedWeylSubgroup b α) :=
  Subgroup.closure (Set.range fun j : {j : Φ.deletedIndex b α // j ≠ i} =>
    Φ.deletedWeylOfIdx b α j)

noncomputable def EuclideanRootSystem.deletedParabolicRootRep
    (α : b.support) (i : Φ.deletedIndex b α) :
    Representation ℝ (Φ.deletedParabolicWeylSubgroup b α i)
      (Φ.deletedSubspace b α) :=
  Φ.deletedRootRep b α |>.comp (Φ.deletedParabolicWeylSubgroup b α i).subtype

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedRootRep_inner
    (α : b.support) (g : Φ.deletedWeylSubgroup b α)
    (x y : Φ.deletedSubspace b α) :
    ⟪Φ.deletedRootRep b α g x, Φ.deletedRootRep b α g y⟫_ℝ =
      ⟪x, y⟫_ℝ := by
  change ⟪(g : Φ.pairing.weylGroup) • (x : E),
    (g : Φ.pairing.weylGroup) • (y : E)⟫_ℝ = ⟪(x : E), (y : E)⟫_ℝ
  exact Φ.weylGroupRootRep_inner (g : Φ.pairing.weylGroup) x y

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedParabolicRootRep_simpleRoot_mem
    (α : b.support) (i : Φ.deletedIndex b α)
    (g : Φ.deletedParabolicWeylSubgroup b α i)
    (k : Φ.deletedIndex b α) :
    Φ.deletedParabolicRootRep b α i g (Φ.deletedSimpleBasis b α k) ∈
      Φ.deletedRootSet b α := by
  change ((Φ.deletedParabolicRootRep b α i g
    (Φ.deletedSimpleBasis b α k) : Φ.deletedSubspace b α) : E) ∈ Φ.rootSet
  simpa [EuclideanRootSystem.deletedParabolicRootRep,
    EuclideanRootSystem.deletedRootRep] using
      Φ.weylGroupRootRep_root_mem_rootSet
        (((g : Φ.deletedWeylSubgroup b α) : Φ.pairing.weylGroup))
        (k : b.support)

omit [Nonempty ι] in
theorem EuclideanRootSystem.reflection_deletedFundamentalWeight_of_ne
    (α : b.support) (i j : Φ.deletedIndex b α) (hji : j ≠ i) :
    Φ.deletedRootRep b α (Φ.deletedWeylOfIdx b α j)
      (Φ.deletedFundamentalWeight b α i) =
        Φ.deletedFundamentalWeight b α i := by
  apply Subtype.ext
  have hinner :
      ⟪(Φ.deletedFundamentalWeight b α i : Φ.deletedSubspace b α),
        Φ.deletedSimpleBasis b α j⟫_ℝ = 0 := by
    rw [Φ.inner_deletedFundamentalWeight_deletedSimple b α i j, if_neg hji]
  have hmul := Φ.coroot_apply_mul_root_normSq b (j : b.support)
    (Φ.deletedFundamentalWeight b α i : E)
  have hinner' :
      ⟪(Φ.deletedFundamentalWeight b α i : E),
        Φ.pairing.root (j : b.support)⟫_ℝ = 0 := by
    simpa using hinner
  rw [hinner', mul_zero] at hmul
  have hnorm : ‖Φ.pairing.root (j : b.support)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (Φ.pairing.ne_zero (j : b.support)))
  have hcoroot :
      Φ.pairing.coroot' (j : b.support)
        (Φ.deletedFundamentalWeight b α i : E) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hnorm
  change Φ.pairing.reflection (j : b.support)
    (Φ.deletedFundamentalWeight b α i : E) =
      (Φ.deletedFundamentalWeight b α i : E)
  rw [Φ.pairing.reflection_apply, hcoroot, zero_smul, sub_zero]

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem EuclideanRootSystem.deletedParabolicRootRep_inner
    (α : b.support) (i : Φ.deletedIndex b α)
    (g : Φ.deletedParabolicWeylSubgroup b α i)
    (x y : Φ.deletedSubspace b α) :
    ⟪Φ.deletedParabolicRootRep b α i g x,
      Φ.deletedParabolicRootRep b α i g y⟫_ℝ = ⟪x, y⟫_ℝ := by
  exact Φ.deletedRootRep_inner b α (g : Φ.deletedWeylSubgroup b α) x y

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedParabolicRootRep_fundamentalWeight_fixed
    (α : b.support) (i : Φ.deletedIndex b α)
    (g : Φ.deletedParabolicWeylSubgroup b α i) :
    Φ.deletedParabolicRootRep b α i g (Φ.deletedFundamentalWeight b α i) =
      Φ.deletedFundamentalWeight b α i := by
  rcases g with ⟨g, hg⟩
  change Φ.deletedRootRep b α g (Φ.deletedFundamentalWeight b α i) =
    Φ.deletedFundamentalWeight b α i
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      exact Φ.reflection_deletedFundamentalWeight_of_ne b α i j j.property
  | one => simp
  | mul x y hx hy ihx ihy =>
      rw [map_mul]
      change Φ.deletedRootRep b α x
        (Φ.deletedRootRep b α y (Φ.deletedFundamentalWeight b α i)) =
          Φ.deletedFundamentalWeight b α i
      rw [ihy, ihx]
  | inv x hx ih =>
      have h := congrArg
        (fun z : Φ.deletedSubspace b α => Φ.deletedRootRep b α x⁻¹ z) ih
      simpa using h.symm

omit [Nonempty ι] in
theorem EuclideanRootSystem.deletedParabolicFixed_mem_span_fundamentalWeight
    (α : b.support) (i : Φ.deletedIndex b α)
    (y : Φ.deletedSubspace b α)
    (hy : ∀ g : Φ.deletedParabolicWeylSubgroup b α i,
      Φ.deletedParabolicRootRep b α i g y = y) :
    y ∈ Submodule.span ℝ {Φ.deletedFundamentalWeight b α i} := by
  have hreflection (j : Φ.deletedIndex b α) (hji : j ≠ i) :
      Φ.pairing.reflection (j : b.support) (y : E) = (y : E) := by
    let g : Φ.deletedParabolicWeylSubgroup b α i :=
      ⟨Φ.deletedWeylOfIdx b α j,
        Subgroup.subset_closure ⟨⟨j, hji⟩, rfl⟩⟩
    have hg := hy g
    have hgE := congrArg (fun z : Φ.deletedSubspace b α => (z : E)) hg
    change Φ.pairing.reflection (j : b.support) (y : E) = (y : E) at hgE
    exact hgE
  have hcoroot (j : Φ.deletedIndex b α) (hji : j ≠ i) :
      Φ.pairing.coroot' (j : b.support) (y : E) = 0 := by
    have href := hreflection j hji
    rw [Φ.pairing.reflection_apply] at href
    have hsmul : Φ.pairing.coroot' (j : b.support) (y : E) •
        Φ.pairing.root (j : b.support) = 0 := sub_eq_self.mp href
    exact (smul_eq_zero.mp hsmul).resolve_right
      (Φ.pairing.ne_zero (j : b.support))
  have hinner (j : Φ.deletedIndex b α) (hji : j ≠ i) :
      ⟪y, Φ.deletedSimpleBasis b α j⟫_ℝ = 0 := by
    have hmul := Φ.coroot_apply_mul_root_normSq b (j : b.support) (y : E)
    rw [hcoroot j hji, zero_mul] at hmul
    have : ⟪(y : E), Φ.pairing.root (j : b.support)⟫_ℝ = 0 := by
      linarith
    simpa using this
  have hdual (j k : Φ.deletedIndex b α) :
      ⟪Φ.deletedSimpleDualBasis b α j, Φ.deletedSimpleBasis b α k⟫_ℝ =
        if j = k then 1 else 0 := by
    simpa [eq_comm] using Φ.inner_deletedDual_deletedSimple b α j k
  have hexpansion := sum_inner_smul_of_inner_dual_basis
    (Φ.deletedSimpleBasis b α) (fun j => Φ.deletedSimpleDualBasis b α j)
    hdual y
  have hsum :
      (∑ j : Φ.deletedIndex b α,
        ⟪y, Φ.deletedSimpleBasis b α j⟫_ℝ •
          Φ.deletedSimpleDualBasis b α j) =
        ⟪y, Φ.deletedSimpleBasis b α i⟫_ℝ •
          Φ.deletedSimpleDualBasis b α i := by
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      rw [hinner j hji]
      simp
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim
  have hydual :
      y = ⟪y, Φ.deletedSimpleBasis b α i⟫_ℝ •
        Φ.deletedSimpleDualBasis b α i :=
    hexpansion.symm.trans hsum
  refine Submodule.mem_span_singleton.mpr
    ⟨⟪y, Φ.deletedSimpleBasis b α i⟫_ℝ /
      Φ.rootLengthHalf (i : b.support), ?_⟩
  have hcancel :
      ⟪y, Φ.deletedSimpleBasis b α i⟫_ℝ /
          Φ.rootLengthHalf (i : b.support) *
        Φ.rootLengthHalf (i : b.support) =
      ⟪y, Φ.deletedSimpleBasis b α i⟫_ℝ := by
    field_simp [ne_of_gt (Φ.rootLengthHalf_pos (i : b.support))]
  calc
    (⟪y, Φ.deletedSimpleBasis b α i⟫_ℝ /
        Φ.rootLengthHalf (i : b.support)) •
        Φ.deletedFundamentalWeight b α i =
      ⟪y, Φ.deletedSimpleBasis b α i⟫_ℝ •
        Φ.deletedSimpleDualBasis b α i := by
      rw [EuclideanRootSystem.deletedFundamentalWeight, smul_smul, hcancel]
    _ = y := hydual.symm

end RootPolytopeProjections
