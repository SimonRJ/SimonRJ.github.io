import ZSupport
noncomputable section
namespace Hopkins.Zeros
open OPAC038 OPAC038.CycleWeights Finset OPAC038.Singletons
open scoped Classical

def avoids (a m : ℕ) (f : ProfileFn) := ∀ i : ℕ, i < m → f (a+i+1) = 0
def avoidSet (n a m : ℕ) := (rows n).filter (avoids a m)

theorem omit_mem {n a m : ℕ} {f : ProfileFn} :
    f ∈ avoidSet n a m ↔ Profile n f ∧ avoids a m f := by
  rw [avoidSet,mem_filter,CycleWeights.mem]

theorem omit_base (n a : ℕ) : (avoidSet n a 0).card = p n := by
  have h : avoidSet n a 0 = rows n := by ext; simp [avoidSet,avoids]
  rw [h,rows,List.toFinset_card_of_nodup (columns_nd n)]
  rfl

theorem omit_rec {n a m : ℕ} (hk : a+m+1 ≤ n) :
    (avoidSet n a (m+1)).card + (avoidSet (n-(a+m+1)) a m).card = (avoidSet n a m).card := by
  let k := a+m+1
  have kp : 1 ≤ k := Nat.succ_pos _
  have hsub : avoidSet n a (m+1) ⊆ avoidSet n a m := by
    intro f hf
    obtain ⟨h,g⟩ := omit_mem.mp hf
    exact omit_mem.mpr ⟨h,fun i hi => g i (by omega)⟩
  have hi : Function.Injective (CycleWeights.add k) := by
    intro f g eq
    funext i
    have := congrFun eq i
    by_cases h : i = k <;> simpa [CycleWeights.add,put,h] using this
  have he : avoidSet n a m \ avoidSet n a (m+1) =
      (avoidSet (n-k) a m).image (CycleWeights.add k) := by
    ext f
    rw [mem_sdiff,omit_mem,omit_mem,mem_image]
    constructor
    · rintro ⟨⟨hf,ho⟩,h⟩
      have hp : 0 < f k := by
        by_contra! hz
        apply h
        refine ⟨hf,fun i hi => ?_⟩
        by_cases e : i = m
        · subst i; exact Nat.eq_zero_of_le_zero hz
        exact ho i (by omega)
      have hf' : f ∈ (rows n).filter (fun g => k ≤ k*g k) :=
        mem_filter.mpr ⟨CycleWeights.mem.mpr hf,Nat.le_mul_of_pos_right _ hp⟩
      rw [inserted kp hk] at hf'
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf'
      refine ⟨g,omit_mem.mpr ⟨CycleWeights.mem.mp hg,fun i hi => ?_⟩,rfl⟩
      simpa [CycleWeights.add,put,show a+i+1 ≠ k by omega] using ho i hi
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨hf,ho⟩ := omit_mem.mp hg
      have hp := mem_image_of_mem (CycleWeights.add k) (CycleWeights.mem.mpr hf)
      rw [← inserted kp hk] at hp
      refine ⟨⟨CycleWeights.mem.mp (mem_filter.mp hp).1,fun i hi => ?_⟩,?_⟩
      · simpa [CycleWeights.add,put,show a+i+1 ≠ k by omega] using ho i hi
      · intro h
        simpa [CycleWeights.add,put,k] using h.2 m (by omega)
  rw [← card_image_of_injective (avoidSet (n-k) a m) hi,←he,card_sdiff hsub]
  exact Nat.add_sub_of_le (card_le_card hsub)
#print axioms omit_rec
