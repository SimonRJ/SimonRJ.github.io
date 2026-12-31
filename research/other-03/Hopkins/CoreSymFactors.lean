import Hopkins.CoreSymPerm
import Hopkins.TailSchurWeyl

/-!
# Cross-height and within-height Weyl factors

For a weakly decreasing sequence of heights, a strict comparison
orders the corresponding labels. Equal labels use the order induced
from the row, including when a block has size zero or one.
-/
noncomputable section
namespace Hopkins
open Finset

variable {n : ℕ} {B : Type*} [LinearOrder B] (h : Fin n → B) (z : Fin n → ℂˣ)

def coreBlockNodes (b : B) := z ∘ coreBlockIndex h b

def coreCross := ∏ j, ∏ i, if h j < h i then 1 - (z j:ℂ) / z i else 1

def coreWithin := ∏ j, ∏ i, if h i = h j ∧ i < j then 1 - (z j:ℂ) / z i else 1

theorem weyl_full_product :
    weylProduct z = ∏ j, ∏ i, if i < j then 1 - (z j:ℂ) / z i else 1 := by
  rw [weyl_earlier_product]
  refine prod_congr rfl fun j _ => ?_
  rw [show Iio j = univ.filter (fun i => i < j) by ext; simp,prod_filter]

theorem weyl_cross_within (hh : Antitone h) :
    weylProduct z = coreCross h z * coreWithin h z := by
  rw [weyl_full_product,coreCross,coreWithin,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hij : i < j
  · rcases (hh hij.le).eq_or_lt with he|he
    · simp [hij,he]
    · simp [hij,he,he.ne']
  · have h' := not_lt_of_ge (hh (le_of_not_gt hij))
    simp [hij,h']

theorem coreCross_reindex (π : Equiv.Perm (Fin n)) (hp : π ∈ corePermSet h) :
    coreCross h (z ∘ π) = coreCross h z := by
  have hπ := (mem_corePermSet h π).mp hp
  unfold coreCross
  rw [← Equiv.prod_comp π (fun j => ∏ i, if h j < h i then 1 - (z j:ℂ) / z i else 1)]
  refine prod_congr rfl fun j _ => ?_
  rw [← Equiv.prod_comp π (fun i => if h (π j) < h i then 1 - (z (π j):ℂ) / z i else 1)]
  simp only [Function.comp_apply,hπ]

theorem coreBlockNodes_reindex (σ : CoreBlockPerms h) (b : B) :
    coreBlockNodes h (z ∘ coreBlockPerm h σ) b = coreBlockNodes h z b ∘ σ b := by
  funext i
  simp only [coreBlockNodes,Function.comp_apply,coreBlockPerm_apply]

variable [Fintype B]

theorem coreWithin_blocks :
    coreWithin h z = ∏ b, weylProduct (coreBlockNodes h z b) := by
  rw [coreWithin,coreBlock_prod h]
  refine prod_congr rfl fun b _ => ?_
  rw [weyl_full_product]
  refine prod_congr rfl fun j _ => ?_
  rw [coreBlock_prod h]
  simp only [coreBlockIndex_height h]
  rw [prod_eq_single b]
  · simp only [coreBlockIndex_lt,eq_self_iff_true,true_and,coreBlockNodes,Function.comp_apply]
  · intro a _ ha
    simp [ha]
  · simp

theorem coreCross_blocks :
    coreCross h z = ∏ b, ∏ a ∈ univ.filter (fun a => b < a), crossProduct (coreBlockNodes h z a)
      (coreBlockNodes h z b) := by
  rw [coreCross,coreBlock_prod h]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_filter]
  have he (a : B) :
      (if b < a then crossProduct (coreBlockNodes h z a) (coreBlockNodes h z b) else 1) =
      ∏ j : Fin (coreBlockSize h b), ∏ i : Fin (coreBlockSize h a),
        if b < a then 1 - (z (coreBlockIndex h b j):ℂ) / z (coreBlockIndex h a i) else 1 := by
    by_cases ha : b < a
    · simp only [if_pos ha,crossProduct,coreBlockNodes,Function.comp_apply]
    · simp [ha]
  simp_rw [he]
  rw [prod_comm (s:=univ) (t:=univ) (f:=fun a (j : Fin (coreBlockSize h b)) =>
    ∏ i : Fin (coreBlockSize h a),
      if b < a then 1 - (z (coreBlockIndex h b j):ℂ) / z (coreBlockIndex h a i) else 1)]
  refine prod_congr rfl fun j _ => ?_
  rw [coreBlock_prod h]
  simp only [coreBlockIndex_height h]

theorem weyl_permute_blocks (hh : Antitone h) (σ : CoreBlockPerms h) :
    weylProduct (z ∘ coreBlockPerm h σ) =
      coreCross h z * ∏ b, weylProduct (coreBlockNodes h z b ∘ σ b) := by
  rw [weyl_cross_within h _ hh,coreCross_reindex h z _ (coreBlockPerm_mem h σ),
    coreWithin_blocks]
  simp only [coreBlockNodes_reindex]

end Hopkins
