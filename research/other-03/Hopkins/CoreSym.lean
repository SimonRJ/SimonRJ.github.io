import Hopkins.CoreSymSum
import Hopkins.TCMany

/-!
# Exact core factor in the character integral

The denominator is the product of the factorials of the actual
multiplicities. The first formula retains the normalised factors as
one product per height. The second formula clears the denominator
and uses the strict-height and equal-height pair products.
-/
noncomputable section
namespace Hopkins
open Finset OPAC038

variable (A : Layout) (z : Fin A.H.length → ℂˣ)

def heightLabel (i : Fin A.H.length) : ↥A.H.toFinset :=
  ⟨A.H.get i,List.mem_toFinset.mpr (A.H.get_mem i)⟩

def heightFactorial := ∏ b ∈ A.H.toFinset, (A.H.count b).factorial

theorem heightLabel_antitone (h : A.H.Pairwise (· ≥ ·)) : Antitone (heightLabel A) := by
  intro i j hij
  rcases hij.eq_or_lt with he|he
  · exact le_of_eq (by rw [he])
  · exact List.pairwise_iff_get.mp h i j he

theorem heightPerms_eq_corePermSet : heightPerms A = corePermSet (heightLabel A) := by
  ext π
  rw [mem_heightPerms,mem_corePermSet]
  simp only [heightLabel,Subtype.mk.injEq]

theorem count_get_height (l : List ℕ) (b : ℕ) :
    (∑ i : Fin l.length, if l.get i = b then 1 else 0) = l.count b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length + 1), if (a :: l).get i = b then 1 else 0) = _
    rw [Fin.sum_univ_succ,List.count_cons]
    have he (i : Fin l.length) : (a :: l).get i.succ = l.get i := rfl
    simp only [List.get_cons_zero,he,ih,beq_iff_eq]
    exact add_comm _ _

theorem heightLabel_size (b : ↥A.H.toFinset) :
    coreBlockSize (heightLabel A) b = A.H.count b.val := by
  rw [coreBlockSize,Fintype.card_subtype,Finset.card_filter,← count_get_height]
  refine sum_congr rfl fun i _ => ?_
  simp only [heightLabel,Subtype.ext_iff]

theorem heightPerms_card : (heightPerms A).card = heightFactorial A := by
  rw [heightPerms_eq_corePermSet,corePermSet_card,heightFactorial]
  simp only [heightLabel_size]
  exact prod_coe_sort A.H.toFinset (fun b => (A.H.count b).factorial)

theorem heightFactorial_pos : 0 < heightFactorial A :=
  (heightPerms_card A) ▸ heightPerms_positive A

theorem targetProduct_height (π : Equiv.Perm (Fin A.H.length)) (hp : π ∈ heightPerms A) :
    targetProduct A.H (z ∘ π) = targetProduct A.H z := by
  have he (i : Fin A.H.length) : Character.target A.H i.val = (A.H.get i:ℤ) := by
    simp [Character.target,List.getElem?_eq_getElem i.isLt]
  have hπ := (mem_heightPerms _ _).mp hp
  rw [targetProduct,targetProduct,← Equiv.prod_comp π
    (fun i : Fin A.H.length => (z i:ℂ) ^ (-Character.target A.H i.val))]
  simp only [Function.comp_apply,he,hπ]

theorem coreWeyl_height_sum :
    coreWeyl A z = targetProduct A.H z * (((heightPerms A).card:ℂ)⁻¹ *
      ∑ π ∈ heightPerms A, weylProduct (z ∘ π)) := by
  rw [coreWeyl,coreAvg,mul_left_comm (targetProduct A.H z)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun π hp => ?_
  rw [targetProduct_height A z π hp]

theorem coreWeyl_blocks (h : A.H.Pairwise (· ≥ ·)) :
    coreWeyl A z = targetProduct A.H z * (
      (∏ b, ∏ a ∈ univ.filter (fun a => b < a),
        crossProduct (coreBlockNodes (heightLabel A) z a) (coreBlockNodes (heightLabel A) z b)) *
      ∏ b, normalizedCoreBlock (coreBlockNodes (heightLabel A) z b)) := by
  rw [coreWeyl_height_sum,heightPerms_eq_corePermSet,
    corePermSet_weyl_average _ _ (heightLabel_antitone A h),coreCross_blocks]

theorem coreWeyl_density (h : A.H.Pairwise (· ≥ ·)) :
    (heightFactorial A:ℂ) * coreWeyl A z =
      targetProduct A.H z * coreCross A.H.get z * coreSquared A.H.get z := by
  have hn : ((heightPerms A).card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (heightPerms_positive A).ne'
  rw [← heightPerms_card,coreWeyl_height_sum,mul_left_comm,mul_inv_cancel_left₀ hn,
    heightPerms_eq_corePermSet,corePermSet_weyl_sum _ _ (heightLabel_antitone A h),mul_assoc]
  have hc : coreCross (heightLabel A) z = coreCross A.H.get z := rfl
  rw [hc]
  simp only [coreSquared,heightLabel,Subtype.ext_iff]

theorem Layout.Fits.coreWeyl_density {A : Layout} {n L : ℕ}
    (h : A.Fits n L) (z : Fin A.H.length → ℂˣ) :
    (heightFactorial A:ℂ) * coreWeyl A z =
      targetProduct A.H z * coreCross A.H.get z * coreSquared A.H.get z :=
  Hopkins.coreWeyl_density A z h.2.2.2.1.2.1

theorem symCore_density (h : A.H.Pairwise (· ≥ ·)) (L n : ℕ) (f : ℕ → ℕ) :
    (heightFactorial A:ℂ) * symCore A L n f z =
      targetProduct A.H z * corePowers n (omitOnes f (tailDegree A.first A.second L)) z *
        coreCross A.H.get z * coreSquared A.H.get z := by
  rw [symCore_eq_coreWeyl,← mul_assoc,coreWeyl_density A z h]
  ring

end Hopkins
