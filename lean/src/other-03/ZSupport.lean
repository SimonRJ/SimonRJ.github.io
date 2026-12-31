import Hopkins.Extremum
import Hopkins.Partitions
noncomputable section
namespace Hopkins.Zeros
open OPAC038 OPAC038.Fermion OPAC038.CycleWeights OPAC038.FrobeniusPoly Finset
open scoped Classical
theorem negative_exp {n r : ℕ} {x : E r} (hx : level n x) (hn : ¬ NN x)
    {f : ProfileFn} (hf : Profile n f) : coeff n x f = 0 := by
  have e := gram_exact n x x hx hx
  rw [K_left _ _ hn, Int.cast_zero,gram,avg] at e
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => div_nonneg
    (mul_self_nonneg (coeff n x i)) (Nat.cast_nonneg (cost n i)))).mp e f (CycleWeights.mem.mpr hf)
  have hc : 0 < cost n f := by
    unfold cost
    apply prod_pos
    intro i hi
    exact Nat.mul_pos (pow_pos (mem_Icc.mp hi).1 _) (Nat.factorial_pos _)
  exact mul_self_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right
    (Nat.cast_ne_zero.mpr hc.ne'))

def box (n : ℕ) := (n.sqrt + (n - n.sqrt*n.sqrt)) :: List.replicate (n.sqrt-1) n.sqrt

theorem box_valid {n : ℕ} (hn : 0 < n) : Reduction.Valid n (box n) := by
  have hs : 1 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  unfold box
  refine ⟨?_,List.pairwise_cons.mpr ⟨?_, List.pairwise_replicate.mpr (.inr le_rfl)⟩,?_⟩
  · rw [List.sum_cons,List.sum_replicate,smul_eq_mul,Nat.sub_mul,one_mul]
    have := Nat.sqrt_le n
    have := Nat.mul_le_mul_left n.sqrt hs
    omega
  · intro i hi
    rw [(List.mem_replicate.mp hi).2]
    omega
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · omega
    rw [(List.mem_replicate.mp h).2]
    omega

theorem box_exp (n : ℕ) (i : Fin ((box n).length-1+1)) :
    exponent (box n) i ≤ (4*n.sqrt : ℕ) := by
  have ht : ((box n)[i.val]?.getD 0) ≤ 3*n.sqrt := by
    by_cases hi : i.val < (box n).length
    · rw [List.getElem?_eq_getElem hi,Option.getD_some]
      have h := List.getElem_mem hi
      have hu := Nat.lt_succ_sqrt n
      rw [Nat.succ_mul,Nat.mul_succ] at hu
      rcases List.mem_cons.mp h with h|h
      · omega
      have := (List.mem_replicate.mp h).2
      omega
    simp [List.getElem?_eq_none (by omega : (box n).length ≤ i.val)]
  have hl : (box n).length-1 ≤ n.sqrt := by simp [box]
  unfold exponent Character.target
  change (((box n)[i.val]?.getD 0 : ℕ) : ℤ) + _ ≤ _
  omega

theorem box_zero {n k : ℕ} (hn : 0 < n) (hk : 4*n.sqrt < k)
    {f : ProfileFn} (hf : Profile n f) (hp : 0 < f k) :
    Character.value n (box n) f = 0 := by
  have kn : k ≤ n := le_of_not_gt fun h => hp.ne' (hf.2.1 k h)
  have h : f ∈ (rows n).filter (fun g => k ≤ k*g k) :=
    mem_filter.mpr ⟨CycleWeights.mem.mpr hf, Nat.le_mul_of_pos_right _ hp⟩
  rw [inserted (by omega) kn] at h
  obtain ⟨g,hg,rfl⟩ := mem_image.mp h
  have he : level n (exponent (box n)) := exponent_sum _ hn _ (box_valid hn)
  have hz : coeff n (exponent (box n)) (CycleWeights.add k g) = 0 := by
    rw [coeff_add _ (by omega) kn (CycleWeights.mem.mp hg)]
    apply sum_eq_zero
    intro i _
    apply negative_exp (he.lower i kn) _ (CycleWeights.mem.mp hg)
    intro hnn
    have := hnn i
    simp only [lower,if_true] at this
    have := box_exp n i
    omega
  rw [value_frobenius]
  unfold coeff at hz
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [cycles_eq]
  exact_mod_cast hz
#print axioms box_zero
