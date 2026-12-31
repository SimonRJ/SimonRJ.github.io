import Hopkins.CoreSym
import Torus
import Hopkins.Contour.PatternStatement

/-!
# The contour density of the core is the symmetrised density

The equal-height factors used on the torus agree with the average of the
Weyl product over permutations of equal heights, up to the product of the
block factorials.
-/
noncomputable section
namespace Hopkins
open Finset OPAC038 OPAC038.EqualBlock OPAC038.Reflection OPAC038.Torus

open Contour (Runs)

theorem _root_.Contour.Runs.length {ks l : List ℕ} (h : Runs ks l) : ks.sum = l.length := by
  induction h with
  | nil => rfl
  | cons k h ks l _ _ ih => simp [ih]

theorem fac_factorial (k : ℕ) : Peel.fac k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Peel.fac,ih,Nat.factorial_succ]

theorem _root_.Contour.Runs.mass {ks l : List ℕ} (h : Runs ks l) :
    ∏ b ∈ l.toFinset, (l.count b).factorial = EqualBlock.mass ks := by
  induction h with
  | nil => rfl
  | cons k h ks l new _ ih =>
    rw [EqualBlock.mass,fac_factorial,← ih]
    have off (b : ℕ) (hb : b ∈ l.toFinset) :
        (List.replicate k h ++ l).count b = l.count b := by
      have ne : h ≠ b := by rintro rfl; exact new (List.mem_toFinset.mp hb)
      rw [List.count_append,List.count_replicate]
      simp [ne]
    by_cases hk : k = 0
    · subst hk
      simp
    have e : (List.replicate k h ++ l).toFinset = insert h l.toFinset := by
      ext b
      simp [List.mem_replicate,hk]
    rw [e,prod_insert (by simpa using new)]
    congr 1
    · rw [List.count_append,List.count_replicate_self,List.count_eq_zero_of_not_mem new,add_zero]
    · exact prod_congr rfl fun b hb => by rw [off b hb]

theorem mem_rootsBack (s k i j : ℕ) :
    (i,j) ∈ rootsBack s k ↔ s ≤ j ∧ j < i ∧ i < s+k := by
  induction k with
  | zero => simp [rootsBack]; omega
  | succ k ih =>
    rw [rootsBack,List.mem_append,ih,band]
    simp only [List.mem_map,List.mem_range,Prod.mk.injEq]
    constructor
    · rintro (⟨a,ha,rfl,rfl⟩|h) <;> omega
    · intro h
      by_cases e : i = s+k
      · exact .inl ⟨j-s,by omega,e.symm,by omega⟩
      · exact .inr (by omega)

theorem nodup_rootsBack (s k : ℕ) : (rootsBack s k).Nodup := by
  induction k with
  | zero => simp [rootsBack]
  | succ k ih =>
    rw [rootsBack,List.nodup_append]
    refine ⟨?_,ih,?_⟩
    · rw [band]
      exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
    · rintro ⟨i,j⟩ hi hj
      rw [mem_rootsBack] at hj
      rw [band,List.mem_map] at hi
      obtain ⟨a,_,h⟩ := hi
      simp only [Prod.mk.injEq] at h
      omega

theorem _root_.Contour.Runs.mem {ks l : List ℕ} (h : Runs ks l) (s i j : ℕ) :
    (i,j) ∈ reverseAll s ks ↔
      s ≤ j ∧ j < i ∧ i < s+l.length ∧ l[i-s]? = l[j-s]? := by
  induction h generalizing s with
  | nil => simp [reverseAll]; omega
  | cons k h ks l new _ ih =>
    rw [reverseAll,List.mem_append,mem_rootsBack,ih]
    rw [List.length_append,List.length_replicate]
    have low (t : ℕ) (ht : t < k) : (List.replicate k h ++ l)[t]? = some h := by
      rw [List.getElem?_append_left (by simpa using ht)]
      simp [ht]
    have high (t : ℕ) (ht : k ≤ t) : (List.replicate k h ++ l)[t]? = l[t-k]? := by
      rw [List.getElem?_append_right (by simpa using ht)]
      simp
    constructor
    · rintro (⟨a,b,c⟩|⟨a,b,c,d⟩)
      · refine ⟨a,b,by omega,?_⟩
        rw [low _ (by omega),low _ (by omega)]
      · refine ⟨by omega,b,by omega,?_⟩
        rw [high _ (by omega),high _ (by omega),Nat.sub_sub,Nat.sub_sub]
        exact d
    · rintro ⟨a,b,c,d⟩
      by_cases hi : i < s+k
      · exact .inl ⟨a,b,hi⟩
      by_cases hj : j < s+k
      · exfalso
        rw [high _ (by omega),low _ (by omega)] at d
        exact new (List.mem_of_getElem? d)
      · refine .inr ⟨by omega,b,by omega,?_⟩
        rw [high _ (by omega),high _ (by omega),Nat.sub_sub,Nat.sub_sub] at d
        exact d

theorem _root_.Contour.Runs.nodup {ks l : List ℕ} (h : Runs ks l) (s : ℕ) : (reverseAll s ks).Nodup := by
  induction h generalizing s with
  | nil => simp [reverseAll]
  | cons k h ks l new r ih =>
    rw [reverseAll,List.nodup_append]
    refine ⟨nodup_rootsBack _ _,ih _,?_⟩
    rintro ⟨i,j⟩ hi hj
    rw [mem_rootsBack] at hi
    rw [r.mem] at hj
    omega

variable {r : ℕ}

theorem list_pairs (φ : ℕ × ℕ → ℂ) (ps : List (ℕ × ℕ)) (nd : ps.Nodup)
    (q : ℕ → ℕ → Prop) [∀ i j, Decidable (q i j)]
    (hp : ∀ i j, (i,j) ∈ ps ↔ i < r ∧ j < r ∧ q i j) :
    (ps.map φ).prod = ∏ j : Fin r, ∏ i : Fin r, if q i j then φ (i.val,j.val) else 1 := by
  rw [← List.prod_toFinset φ nd,prod_comm,← Fintype.prod_prod_type'
    (f := fun i j : Fin r => if q i j then φ (i.val,j.val) else 1),← prod_filter]
  symm
  refine prod_bij (fun p _ => (p.1.val,p.2.val)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    rw [List.mem_toFinset,hp]
    exact ⟨i.isLt,j.isLt,(mem_filter.mp h).2⟩
  · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · rintro ⟨i,j⟩ h
    rw [List.mem_toFinset,hp] at h
    exact ⟨(⟨i,h.1⟩,⟨j,h.2.1⟩),mem_filter.mpr ⟨mem_univ _,h.2.2⟩,rfl⟩
  · intros; rfl

/-- The nodes of a torus chart as units. -/
def radiusNodes (ρ : Radii) (x : T r) (i : Fin r) : ℂˣ :=
  Units.mk0 (wave ρ i 1 x) (by
    unfold wave
    rw [dif_pos i.isLt]
    refine mul_ne_zero (zpow_ne_zero _ (Units.ne_zero _)) ?_
    rw [fourier_apply]
    exact Circle.coe_ne_zero _)

theorem radiusNodes_zpow (ρ : Radii) (x : T r) (i : Fin r) (k : ℤ) :
    (radiusNodes ρ x i:ℂ)^k = wave ρ i k x := by
  have ne := (radiusNodes ρ x i).ne_zero
  induction k using Int.induction_on with
  | hz => rw [zpow_zero]; simp [wave]
  | hp n ih => rw [zpow_add_one₀ ne,ih,wave_add]; rfl
  | hn n ih =>
    have h := wave_add ρ i (-(n:ℤ)-1) 1 x
    rw [sub_add_cancel,← ih] at h
    rw [zpow_sub_one₀ ne,h]
    exact mul_inv_cancel_right₀ ne _

theorem torus_monomial (ρ : Radii) (x : T r) (H : List ℕ) (e : Character.Exp)
    (he : ∀ i, i < r → e i = Character.target H i) :
    mon ρ e x = targetProduct H (radiusNodes ρ x) := by
  unfold mon targetProduct
  refine prod_congr rfl fun i _ => ?_
  rw [radiusNodes_zpow,he i i.isLt]

theorem torus_weyl (ρ : Radii) (x : T r) (i j : Fin r) :
    Torus.weyl ρ (i.val,j.val) x = 1 - (radiusNodes ρ x j:ℂ)/radiusNodes ρ x i := by
  have a := radiusNodes_zpow ρ x i (-1)
  have b := radiusNodes_zpow ρ x j 1
  rw [zpow_neg_one] at a
  rw [zpow_one] at b
  rw [Torus.weyl,← a,← b,div_eq_mul_inv,mul_comm]

theorem torus_trace (ρ : Radii) (x : T r) (k : ℕ) :
    Torus.S ρ (k:ℤ) x = tracePower (radiusNodes ρ x) k := by
  rw [Torus.Spread.sum_form,tracePower]
  apply sum_congr rfl
  intro i _
  rw [← radiusNodes_zpow,zpow_natCast]

theorem torus_core (A : Layout) (ks : List ℕ) (hr : Runs ks A.H)
    (sorted : A.H.Pairwise (· ≥ ·)) (ρ : Radii) (x : T A.H.length) :
    mon ρ (Character.target A.H) x *
      (discriminant ρ (reverseAll 0 ks) x * discriminant ρ (roots A.H.length) x) =
    (EqualBlock.mass ks:ℂ) * coreWeyl A (radiusNodes ρ x) := by
  have hm : EqualBlock.mass ks = heightFactorial A := hr.mass.symm
  rw [hm,coreWeyl_density A _ sorted,torus_monomial ρ x A.H _ (fun _ _ => rfl),mul_assoc]
  congr 1
  have a : discriminant ρ (roots A.H.length) x =
      ∏ j : Fin A.H.length, ∏ i : Fin A.H.length, if i.val < j.val then
        1 - (radiusNodes ρ x j:ℂ)/radiusNodes ρ x i else 1 := by
    rw [discriminant,list_pairs (r:=A.H.length) _ _ (roots_nd _) (fun i j => i < j)
      (fun i j => by rw [roots_spec]; omega)]
    simp only [torus_weyl]
  have b : discriminant ρ (reverseAll 0 ks) x =
      ∏ j : Fin A.H.length, ∏ i : Fin A.H.length,
        if j.val < i.val ∧ A.H[i.val]? = A.H[j.val]? then
        1 - (radiusNodes ρ x j:ℂ)/radiusNodes ρ x i else 1 := by
    rw [discriminant,list_pairs (r:=A.H.length) _ _ (hr.nodup 0)
      (fun i j => j < i ∧ A.H[i]? = A.H[j]?)
      (fun i j => by rw [hr.mem]; simp only [Nat.sub_zero]; constructor <;> (rintro h; simp only [zero_add] at *; refine ⟨?_,?_,?_⟩ <;> first | omega | tauto | skip))]
    simp only [torus_weyl]
  have c : discriminant ρ (reverseAll 0 ks) x =
      ∏ j : Fin A.H.length, ∏ i : Fin A.H.length,
        if A.H.get i = A.H.get j ∧ i < j then
        1 - (radiusNodes ρ x i:ℂ)/radiusNodes ρ x j else 1 := by
    rw [b,prod_comm]
    refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
    have e : (i.val < j.val ∧ A.H[j.val]? = A.H[i.val]?) ↔ (A.H.get i = A.H.get j ∧ i < j) := by
      rw [List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem i.isLt,Option.some_inj]
      exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩
    simp only [e]
  rw [a,c,coreCross,coreSquared,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have mono (h : i < j) : A.H.get j ≤ A.H.get i := List.pairwise_iff_get.mp sorted i j h
  by_cases hij : i < j
  · have hv : i.val < j.val := hij
    rcases (mono hij).lt_or_eq with lt|eq
    · simp only [hv,hij,lt,ne_of_gt lt,if_true,and_true,if_false,one_mul,mul_one]
    · simp only [hv,hij,eq,lt_irrefl,if_true,and_true,if_false,one_mul]
      ring
  · have hv : ¬ i.val < j.val := hij
    have hn : ¬ A.H.get j < A.H.get i := by
      intro h
      rcases (not_lt.mp hij).lt_or_eq with lt|eq
      · exact absurd h (not_lt.mpr (List.pairwise_iff_get.mp sorted j i lt))
      · rw [eq] at h; exact lt_irrefl _ h
    simp only [hv,hij,hn,if_false,and_false,mul_one]

end Hopkins
