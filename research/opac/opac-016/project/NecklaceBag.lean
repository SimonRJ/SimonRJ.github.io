import Necklaces

/-!
A shift-invariant inventory is uniquely a multiset of primitive binary
necklaces. Expanding one copy takes every one of its distinct rotations once.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev Color := { C : Finset Stream // ∃ w, Periodic w ∧ C=necklace w }

namespace Color

def ofWord {w : Stream} (p : Periodic w) : Color := ⟨necklace w,w,p,rfl⟩

variable {c d : Color} {w : Stream}

theorem info (h : w∈c.val) : Periodic w ∧ necklace w=c.val := by
  obtain ⟨v,p,e⟩ := c.property
  rw [e] at h ⊢
  exact p.orbit_member h

theorem inhabited (c : Color) : ∃ v, v ∈ c.val := by
  obtain ⟨v,p,e⟩ := c.property
  exact ⟨v,e.symm ▸ p.member⟩

theorem positive (c : Color) : 0<c.val.card := card_pos.mpr c.inhabited

theorem unique (hv : w∈c.val) (hv' : w∈d.val) : c=d :=
  Subtype.ext ((info hv).2.symm.trans (info hv').2)

theorem closed (h : w∈c.val) (a : ℕ) : Shift a w ∈ c.val := by
  rw [←(info h).2]
  exact (info h).1.rotated a

theorem invariant (c : Color) : c.val.val.map (Shift 1) = c.val.val := by
  have nd : (c.val.val.map (Shift 1)).Nodup := by
    apply (Multiset.nodup_map_iff_inj_on c.val.nodup).mpr
    exact fun _ hx _ hy e => shift_injective (info hx).1 (info hy).1 e
  apply (nd.ext c.val.nodup).mpr
  intro v
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact closed hw 1
  intro h
  obtain ⟨a,ha⟩ := (info h).1.back 1
  exact ⟨_,closed h a,(shift_comm _ _ _).trans ha⟩
end Color

def expand (B : Multiset Color) : Multiset Stream := B.bind fun c => c.val.val

theorem expand_count {c : Color} {w : Stream} (h : w∈c.val) (B : Multiset Color) :
    (expand B).count w = B.count c := by
  induction B using Multiset.induction_on with
  | empty => simp [expand]
  | cons d B ih =>
    rw [expand,Multiset.cons_bind,Multiset.count_add,Multiset.count_cons]
    rw [expand] at ih
    rw [ih,add_comm]
    by_cases eq : c=d
    · subst d
      rw [if_pos rfl,Multiset.count_eq_one_of_mem c.val.nodup h]
    rw [if_neg eq,Multiset.count_eq_zero_of_not_mem (fun t => eq (Color.unique h t))]

theorem expand_injective : Function.Injective expand := by
  intro B D e
  apply Multiset.ext.mpr
  intro c
  obtain ⟨v,hv⟩ := c.inhabited
  rw [←expand_count hv,←expand_count hv,e]

theorem expand_inv (B : Multiset Color) : (expand B).map (Shift 1)=expand B := by
  simp only [expand,Multiset.map_bind,Color.invariant]

theorem periodic_mem {B : Multiset Stream} (inv : B.map (Shift 1)=B)
    {w : Stream} (h : w∈B) : Periodic w := by
  have pos := Multiset.card_pos_iff_exists_mem.mpr (show ∃ x, x ∈ B from ⟨w,h⟩)
  let A : Inventory (B.card-1) := ⟨B,by omega,inv⟩
  obtain ⟨S,e⟩ := (inventory_bijective _).2 A
  have hs : w ∈ (inventory S).val := by rw [e];exact h
  change w ∈ univ.val.map (tape S) at hs
  obtain ⟨x,_,eq⟩ := Multiset.mem_map.mp hs
  rw [←eq]
  exact tape_periodic S x

theorem rotation_le {B : Multiset Stream} (inv : B.map (Shift 1)=B)
    {w : Stream} (h : w∈B) : (necklace w).val ≤ B := by
  have all (a : ℕ) : Shift a w ∈ B := by
    induction a with
    | zero => rwa [shift_zero]
    | succ a ih =>
      rw [show a+1=1+a by omega,shift_sum,←inv]
      exact Multiset.mem_map.mpr ⟨_,ih,rfl⟩
  apply Multiset.le_iff_count.mpr
  intro v
  by_cases m : v∈(necklace w).val
  · rw [Multiset.count_eq_one_of_mem (necklace w).nodup m]
    obtain ⟨i,_,rfl⟩ := mem_image.mp (show v ∈ necklace w from m)
    exact Multiset.count_pos.mpr (all _)
  rw [Multiset.count_eq_zero_of_not_mem m]
  exact Nat.zero_le _

theorem expand_exists (B : Multiset Stream) (inv : B.map (Shift 1)=B) :
    ∃ b : Multiset Color, expand b=B := by
  by_cases h : B=0
  · exact ⟨0,by simp [expand,h]⟩
  obtain ⟨w,m⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr h)
  let c := Color.ofWord (periodic_mem inv m)
  have le : c.val.val ≤ B := rotation_le inv m
  let D := B-c.val.val
  have e : D+c.val.val=B := Multiset.sub_add_cancel le
  have idD : D.map (Shift 1)=D := by
    apply add_right_cancel (b := c.val.val)
    rw [←Color.invariant c,←Multiset.map_add,Color.invariant,e,inv]
  have lt : D.card<B.card := by
    have l := congrArg Multiset.card e
    rw [Multiset.card_add,←card_def] at l
    have t := c.positive
    omega
  obtain ⟨b,rfl'⟩ := expand_exists D idD
  refine ⟨c ::ₘ b,?_⟩
  rw [expand,Multiset.cons_bind,add_comm]
  rw [expand] at rfl'
  rwa [rfl']
termination_by B.card

abbrev Palettes (n : ℕ) := {b : Multiset Color // (expand b).card=n+1}

def paletteMap {n : ℕ} (b : Palettes n) : Inventory n :=
  ⟨expand b.val,b.property,expand_inv _⟩

def paletteEquiv (n : ℕ) : Palettes n ≃ Inventory n := by
  apply Equiv.ofBijective paletteMap
  constructor
  · intro b c e
    exact Subtype.ext (expand_injective (congrArg Subtype.val e))
  intro B
  obtain ⟨b,h⟩ := expand_exists _ B.property.2
  exact ⟨⟨b,h.symm ▸ B.property.1⟩,Subtype.ext h⟩

#print axioms expand_count
#print axioms expand_injective
#print axioms expand_inv
#print axioms expand_exists
#print axioms paletteEquiv
end
end Valley
