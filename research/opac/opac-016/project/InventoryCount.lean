import Fibers

/-! The raw coefficients count shift-invariant multisets with a prescribed
number of initial ones and prescribed cycle counts read from the multiset. -/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n : ℕ}

def classOf (B : Multiset Stream) (d : ℕ) :=
  (∑ w ∈ B.toFinset, points w (B.count w) d)/d

def firstOnes (B : Multiset Stream) :=
  B.countP (fun w => w 0)

theorem mem_inventory (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
    tape S x ∈ (inventory S).val.toFinset := by
  rw [Multiset.mem_toFinset]
  change tape S x ∈ univ.val.map (tape S)
  apply Multiset.mem_map.mpr
  exact ⟨x,by simp,rfl⟩

theorem inventory_points (S : Finset (Fin (n+1))) (d : ℕ) :
    ∑ w ∈ (inventory S).val.toFinset, points w ((inventory S).val.count w) d =
      (stratum (encode S) d).card := by
  simp_rw [←point_count]
  refine (sum_card_fiberwise_eq_card_filter (stratum (encode S) d) (inventory S).val.toFinset (tape S)).trans ?_
  rw [filter_true_of_mem (fun i _ => mem_inventory S i)]

theorem inventory_class (S : Finset (Fin (n+1))) :
    classOf (inventory S).val = cycles (encode S) := by
  funext d
  rw [classOf,inventory_points]
  rfl

theorem inventory_weight (S : Finset (Fin (n+1))) :
    firstOnes (inventory S).val=S.card := by
  change Multiset.countP (fun w : Stream => w 0) (bag (tape S)) = S.card
  rw [bag,Multiset.countP_map,←filter_val,←card_def]
  apply card_bij (fun i _ => encode S i)
  · intro i hi
    exact (mem_filter.mp hi).2
  · exact fun _ _ _ _ e => (encode S).injective e
  intro x hx
  refine ⟨(encode S).symm x,mem_filter.mpr ⟨mem_univ _,?_⟩, (encode S).apply_symm_apply _⟩
  change encode S ((encode S).symm x) ∈ S
  rwa [Equiv.apply_symm_apply]

theorem class_partition (B : Inventory n) : Partition n (classOf B.val) := by
  obtain ⟨S,rfl⟩ := (inventory_bijective n).2 B
  rw [inventory_class]
  exact cycles_partition _

abbrev InventoryAt (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :=
  {B : Inventory n // firstOnes B.val=k ∧ classOf B.val=m}

def classEquiv (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    SignedMask (fun σ : Perm n => cycles σ=m) k ≃ InventoryAt n m k := by
  apply Equiv.subtypeEquiv (inventoryEquiv n)
  intro S
  change (S.card=k ∧ cycles (encode S)=m) ↔
    firstOnes (inventory S).val=k ∧ classOf (inventory S).val=m
  rw [inventory_class,inventory_weight]

local instance inventoryFinite (n : ℕ) : Fintype (Inventory n) :=
  Fintype.ofEquiv _ (inventoryEquiv n)

def inventoryCount (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :=
  Fintype.card (InventoryAt n m k)

theorem signed_eq_inventory (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    signedRow n m k = inventoryCount n m k := by
  rw [signed_eq_raw]
  exact congrArg Nat.cast (Fintype.card_congr (classEquiv n m k))

theorem inventory_zero (n : ℕ) (m : ℕ → ℕ) :
    (inventoryCount n m 0 : ℤ) = hookRow n m 0 := by
  rw [←signed_eq_inventory,signed_zero]

theorem inventory_succ (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    (inventoryCount n m (k+1) : ℤ) = hookRow n m (k+1) + hookRow n m k := by
  rw [←signed_eq_inventory,signed_succ]

theorem problem_inventory : Problem ↔
    ∀ n m, Partition n m → ∃ a : ℕ → ℤ, Band.Unimodal a ∧
      a 0 = inventoryCount n m 0 ∧
      (∀ k, a (k+1)+a k = inventoryCount n m (k+1)) := by
  rw [problem_iff]
  simp_rw [signed_eq_inventory]

#print axioms inventory_points
#print axioms inventory_class
#print axioms inventory_weight
#print axioms classEquiv
#print axioms signed_eq_inventory
#print axioms inventory_zero
#print axioms inventory_succ
#print axioms problem_inventory
end
end Valley
