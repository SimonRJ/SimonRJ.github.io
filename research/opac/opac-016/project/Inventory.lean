import Tableau
import Mathlib.Data.List.OfFn

/-!
Unordered shift-invariant inventories of binary streams. Repetition is counted
by multiset multiplicity. Every such inventory has exactly one signed mask.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ}

/-- For finitely many streams, one common finite key depth distinguishes
all distinct rows. -/
theorem commonDepth (w : Fin (n+1) → Stream) :
    ∃ T : ℕ, ∀ i j, (∃ t, key t (w i) < key t (w j)) → key T (w i) < key T (w j) := by
  let f (x : Fin (n+1) × Fin (n+1)) :=
    if h : ∃ t, key t (w x.1)<key t (w x.2) then Nat.find h else 0
  refine ⟨univ.sup f,?_⟩
  intro i j e
  have m : f (i,j) ≤ univ.sup f := le_sup (mem_univ _)
  unfold f at m
  rw [dif_pos e] at m
  exact refined _ _ _ _ (Nat.find_spec e) m

theorem order_nat (u : Fin (n+1) → ℕ) :
    ∃ τ : Perm n, Monotone (fun i => u (τ i)) := by
  let f (i : Fin (n+1)) := u i * (n+1) + i.val
  have strict (i j) (lt : u i < u j) : f i < f j := by
    have t := Nat.mul_le_mul_right (n+1) (show u i+1 ≤ u j from lt)
    rw [Nat.add_mul,one_mul] at t
    unfold f
    omega
  have inj : Function.Injective f := by
    intro i j h
    rcases lt_trichotomy (u i) (u j) with a|a|a
    · exact ((strict i j a).ne h).elim
    · unfold f at h
      rw [a] at h
      exact Fin.ext (Nat.add_left_cancel h)
    · exact ((strict j i a).ne h.symm).elim
  let S := univ.image f
  have card : S.card=n+1 := by unfold S;rw [card_image_of_injective _ inj,card_fin]
  let g : Fin (n+1) → {z // z ∈ S} :=
    fun i => ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j h
      exact inj (congrArg Subtype.val h)
    intro z
    obtain ⟨i,_,e⟩ := mem_image.mp z.property
    exact ⟨i,Subtype.ext e⟩
  let e := Equiv.ofBijective g bij
  let o := S.orderIsoOfFin card
  let τ : Perm n := o.toEquiv.trans e.symm
  have eq (i) : f (τ i) = (o i).val := congrArg Subtype.val (e.apply_symm_apply (o i))
  refine ⟨τ,?_⟩
  intro i j le
  by_contra! gt
  have bad := strict _ _ gt
  rw [eq,eq] at bad
  exact not_lt_of_ge (show (o i).val ≤ (o j).val from o.monotone le) bad

theorem sort_streams (w : Fin (n+1) → Stream) :
    ∃ τ : Perm n, Sorted (fun i => w (τ i)) := by
  obtain ⟨T,ht⟩ := commonDepth w
  obtain ⟨τ,m⟩ := order_nat (fun i => key T (w i))
  refine ⟨τ,?_⟩
  intro t i j le
  exact le_of_not_gt (fun g => (not_lt_of_ge (m le)) (ht _ _ ⟨t,g⟩))

def bag (w : Fin (n+1) → Stream) := univ.val.map w

theorem size_bag (w : Fin (n+1) → Stream) : (bag w).card=n+1 := by
  rw [bag,Multiset.card_map,←card_def,card_fin]

theorem bag_count (w : Fin (n+1) → Stream) (x : Stream) :
    (bag w).count x = Fintype.card {i // w i=x} := by
  rw [bag,Multiset.count_map,Fintype.card_subtype,card_def,filter_val]
  simp_rw [show ∀ i, x = w i ↔ w i=x from fun _ => eq_comm]

theorem reorder {w v : Fin (n+1) → Stream} (e : bag w=bag v) :
    ∃ τ : Perm n, ∀ i, w i = v (τ i) := by
  have h (x : Stream) : Fintype.card {i // w i=x} = Fintype.card {i // v i=x} := by
    rw [←bag_count,←bag_count,e]
  let f (x : Stream) := Fintype.equivOfCardEq (h x)
  exact ⟨Equiv.ofFiberEquiv f,fun i => (Equiv.ofFiberEquiv_map f i).symm⟩

theorem bag_reorder (w : Fin (n+1) → Stream) (τ : Perm n) :
    bag (fun i => w (τ i)) = bag w := by
  apply Multiset.ext.mpr
  intro x
  rw [bag_count,bag_count,Fintype.card_subtype,Fintype.card_subtype]
  apply card_bij (fun i _ => τ i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => τ.injective h
  intro y hy
  refine ⟨τ.symm y,?_,τ.apply_symm_apply y⟩
  rw [mem_filter,τ.apply_symm_apply]
  exact ⟨mem_univ _,(mem_filter.mp hy).2⟩

theorem bag_ofFn (w : Fin (n+1) → Stream) :
    bag w = (List.ofFn w : Multiset Stream) := by
  rw [bag,val_univ_fin,←List.ofFn_id]
  exact congrArg (fun l : List Stream => (l : Multiset Stream)) (List.map_ofFn id w)

theorem list_streams (n : ℕ) (l : List Stream) (e : l.length=n+1) :
    ∃ w : Fin (n+1) → Stream, bag w=(l : Multiset Stream) := by
  have t : ∀ m : ℕ, l.length=m → ∃ w : Fin m → Stream, List.ofFn w=l := by
    intro m hm
    subst m
    exact ⟨l.get,List.ofFn_get l⟩
  obtain ⟨w,eq⟩ := t _ e
  exact ⟨w,by rw [bag_ofFn,eq]⟩

theorem bag_exists (n : ℕ) (b : Multiset Stream) (size : b.card=n+1) :
    ∃ w : Fin (n+1) → Stream, Sorted w ∧ bag w=b := by
  obtain ⟨w,e⟩ := list_streams n b.toList (by rw [Multiset.length_toList,size])
  obtain ⟨τ,h⟩ := sort_streams w
  refine ⟨_,h,?_⟩
  rw [bag_reorder,e,Multiset.coe_toList]

theorem bag_closed (w : Fin (n+1) → Stream) :
    (bag w).map (Shift 1) = bag w ↔ Closed w := by
  have e : (bag w).map (Shift 1) = bag (fun i => Shift 1 (w i)) := Multiset.map_map _ _ _
  rw [e]
  constructor
  · intro h
    obtain ⟨τ,eq⟩ := reorder h
    exact ⟨τ,fun i => (eq i).symm⟩
  rintro ⟨τ,eq⟩
  have a : (fun i => Shift 1 (w i)) = (fun i => w (τ i)) := funext (fun i => (eq i).symm)
  rw [a,bag_reorder]

abbrev Inventory (n : ℕ) :=
  {b : Multiset Stream // b.card=n+1 ∧ b.map (Shift 1)=b}

def inventory (S : Finset (Fin (n+1))) : Inventory n :=
  ⟨bag (tape S),size_bag _,(bag_closed _).mpr (tape_closed S)⟩

theorem inventory_bijective (n : ℕ) :
    Function.Bijective (inventory (n:=n)) := by
  constructor
  · intro S T e
    obtain ⟨τ,eq⟩ := reorder (w:=tape S) (v:=tape T) (congrArg Subtype.val e)
    exact tape_injective (sorted_unique (tape_sorted _) (tape_sorted _) τ eq)
  intro B
  obtain ⟨w,hw,eq⟩ := bag_exists n B.val B.property.1
  have c : Closed w := (bag_closed w).mp (by rw [eq];exact B.property.2)
  obtain ⟨τ,p⟩ := c
  apply Exists.intro (mark w τ)
  apply Subtype.ext
  change bag (tape (mark w τ)) = B.val
  rw [realizes hw τ p,eq]

/-- Unrestricted binary masks correspond one-to-one to all finite
shift-invariant multisets of the same size. -/
def inventoryEquiv (n : ℕ) : Finset (Fin (n+1)) ≃ Inventory n :=
  Equiv.ofBijective _ (inventory_bijective n)

#print axioms sort_streams
#print axioms reorder
#print axioms bag_exists
#print axioms bag_closed
#print axioms inventoryEquiv
end
end Valley
