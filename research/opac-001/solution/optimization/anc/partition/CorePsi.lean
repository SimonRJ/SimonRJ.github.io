import CoreEuler
namespace OPAC.Core.Frozen.Euler
open List

def selected (l : List Nat) : Mask := fun i => decide (i∈l)

theorem base : joint (selected [])=Psi := by
  funext u t
  rw [joint,Psi,catalog]
  split
  · let n := (5*t-1).toNat
    have g : n%5=4 := by unfold n;omega
    have a : (blank (selected []) n).Perm (objects n) := by
      apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (objects_unique _)) (objects_unique _)).mpr
      intro x
      change x∈blank (selected []) n ↔ x∈objects n
      rw [blank_iff _ g,proper_iff g]
      constructor
      · exact And.left
      · intro z
        exact ⟨z,(clear_iff _ z.1).mpr (by simp [allowed,selected])⟩
    have p : ((parts n).map stamp).Perm ((objects n).map tagOf) := by
      have e := (inventory_stats n).map Prod.snd
      rw [List.map_map,List.map_map] at e;exact e
    exact congrArg Int.ofNat (((a.map tagOf).trans p.symm).count_eq u)
  · rfl

theorem powerList {l : List Nat} (d : l.Nodup) (v : ∀ i∈l,i<10) :
    power l.length Psi=joint (selected l) := by
  induction l with
  | nil => exact base.symm
  | cons i l ih =>
    obtain ⟨e,g⟩ := List.nodup_cons.mp d
    have y : includeAt (selected l) i=selected (i::l) := by
      funext j
      by_cases f : j=i <;> simp [includeAt,selected,f]
    rw [List.length_cons,power,ih g (fun j m => v j (List.mem_cons_of_mem _ m)),
      factor (v i (by simp)) (by simp [selected,e]),y]

theorem product (m : Mask) : power (number m) Psi=joint m := by
  let l := (List.range 10).filter m
  have f : l.Nodup := List.Pairwise.filter _ List.nodup_range
  have v : ∀ i∈l,i<10 := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  rw [show number m=l.length by rfl,powerList f v]
  have c (t : Int) : (catalog (selected l) t).Perm (catalog m t) := by
    apply (List.perm_ext_iff_of_nodup (catalog_nd ..) (catalog_nd ..)).mpr
    intro z
    have e : allowed (selected l) z.1 ↔ allowed m z.1 := by
      constructor <;> intro h i u b <;> apply h i u <;> simpa [selected,l,u] using b
    rw [catalog_mem,catalog_mem,e]
  funext u t
  exact congrArg Int.ofNat (((c t).map tagOf).count_eq u)

def PositiveAt (F : Series) (t : Int) := ∀ j : Int, ∃ c : Int → Nat, ∀ i : Int,
    F (j,i) t=↑(c i+c (i-1)+c (i-2)+c (i-3)+c (i-4))
def IntervalPositive (F : Series) := ∀ t : Int, PositiveAt F t

theorem catalogPositive (m : Mask) : IntervalPositive (joint m) ↔ Positive m := by
  constructor
  · intro h n b j
    let t := ((n:Int)+1)/5
    have k : 0<t := by unfold t;omega
    have z : (5*t-1).toNat=n := by unfold t;omega
    obtain ⟨c,d⟩ := h t j
    refine ⟨c,fun i => ?_⟩
    have e := d i
    rw [joint,catalog,ite_eq_left k,z] at e
    exact Int.ofNat_inj.mp e
  · intro h t j
    by_cases k : 0<t
    · obtain ⟨c,d⟩ := h (5*t-1).toNat (by omega) j
      exact ⟨c,fun i => by rw [joint,catalog,ite_eq_left k,d]⟩
    · exact ⟨fun _ => 0,fun i => by simp [joint,catalog,k]⟩

theorem maskBound (m : Mask) : IntervalPositive (power (number m) Psi) ↔ number m≤9 := by
  rw [product,catalogPositive,sharpCoefficient]

#print axioms product
#print axioms maskBound
end OPAC.Core.Frozen.Euler
