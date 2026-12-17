import InventoryCount

/-! Primitive rotation orbits of periodic binary streams. -/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {w v : Stream}

def Periodic (w : Stream) := ∃ q, 0<q ∧ Shift q w=w

theorem shift_sum (a b : ℕ) (w : Stream) :
    Shift (a+b) w = Shift a (Shift b w) := by
  funext i
  unfold Shift
  rw [show a+b+i=b+(a+i) by omega]

@[simp] theorem shift_zero (w : Stream) : Shift 0 w = w := by
  funext i
  simp [Shift]

theorem shift_comm (a b : ℕ) (w : Stream) :
    Shift a (Shift b w)=Shift b (Shift a w) := by
  rw [←shift_sum,add_comm,shift_sum]

theorem Periodic.spec (p : Periodic w) :
    0<rootLength w ∧ Shift (rootLength w) w=w := by
  unfold rootLength
  unfold Periodic at p
  rw [dif_pos p]
  exact Nat.find_spec p

theorem Periodic.minimal (p : Periodic w) (a : ℕ) (h : 0<a) (ret : Shift a w=w) :
    rootLength w ≤ a := by
  unfold rootLength
  unfold Periodic at p
  rw [dif_pos p]
  exact Nat.find_min' p ⟨h,ret⟩

theorem Periodic.shift (p : Periodic w) (a : ℕ) : Periodic (Shift a w) :=
  ⟨rootLength w,p.spec.1,by rw [shift_comm,p.spec.2]⟩

theorem Periodic.mul (p : Periodic w) (a : ℕ) :
    Shift (rootLength w*a) w=w := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ,shift_sum,p.spec.2,ih]

theorem Periodic.reduce (p : Periodic w) (a : ℕ) :
    Shift a w=Shift (a%rootLength w) w := by
  calc
    _ = Shift (a%rootLength w+rootLength w*(a/rootLength w)) w := by rw [Nat.mod_add_div]
    _ = _ := by rw [shift_sum,p.mul]

theorem Periodic.back (p : Periodic w) (a : ℕ) :
    ∃ b, Shift b (Shift a w)=w := by
  have h := Nat.mul_le_mul_right a p.spec.1
  rw [Nat.one_mul] at h
  exact ⟨rootLength w*a-a,by rw [←shift_sum,Nat.sub_add_cancel h,p.mul]⟩

theorem Periodic.root_shift (p : Periodic w) (a : ℕ) :
    rootLength (Shift a w)=rootLength w := by
  obtain ⟨b,hb⟩ := p.back a
  apply le_antisymm
  · exact (p.shift a).minimal _ p.spec.1 (by rw [shift_comm,p.spec.2])
  apply p.minimal _ (p.shift a).spec.1
  have e := congrArg (Shift b) (p.shift a).spec.2
  rwa [shift_comm b,hb] at e

theorem Periodic.distinct (p : Periodic w) :
    Set.InjOn (fun a => Shift a w) (range (rootLength w) : Set ℕ) := by
  have aux (i j : ℕ) (lt : i<j) (hj : j<rootLength w)
      (eq : Shift i w=Shift j w) : False := by
    have e : Shift (j-i) (Shift i w) = Shift i w := by
      rw [←shift_sum,Nat.sub_add_cancel lt.le,eq]
    have t := (p.shift i).minimal _ (by omega) e
    rw [p.root_shift] at t
    omega
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|l|l
  · exact (aux _ _ l (mem_range.mp hj) eq).elim
  · exact l
  exact (aux _ _ l (mem_range.mp hi) eq.symm).elim

def necklace (w : Stream) := (range (rootLength w)).image (fun a => Shift a w)
def load (C : Finset Stream) := (C.filter (fun w => w 0)).card

theorem Periodic.necklace_size (p : Periodic w) : (necklace w).card=rootLength w := by
  unfold necklace
  rw [card_image_of_injOn p.distinct,card_range]

theorem Periodic.necklace_load (p : Periodic w) : load (necklace w) = ones w := by
  unfold load ones weight
  rw [card_filter]
  symm
  apply sum_bij (fun a _ => Shift a w)
  · intro a ha
    exact mem_image_of_mem _ ha
  · intro i hi j hj h
    exact p.distinct hi hj h
  · intro v hv
    obtain ⟨i,hi,e⟩ := mem_image.mp hv
    exact ⟨i,hi,e⟩
  · intro a _
    simp [Shift]

theorem Periodic.member (p : Periodic w) : w ∈ necklace w :=
  mem_image.mpr ⟨0,mem_range.mpr p.spec.1,shift_zero w⟩

theorem Periodic.rotated (p : Periodic w) (a : ℕ) : Shift a w ∈ necklace w :=
  mem_image.mpr ⟨a%rootLength w,mem_range.mpr (Nat.mod_lt _ p.spec.1),(p.reduce a).symm⟩

theorem Periodic.same_orbit (p : Periodic w) (a : ℕ) :
    necklace (Shift a w)=necklace w := by
  have sub : ∀ y : Stream, Periodic y → ∀ i, necklace (Shift i y) ⊆ necklace y := by
    intro y h i x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [←shift_sum]
    exact h.rotated _
  apply Subset.antisymm (sub _ p a)
  obtain ⟨b,e⟩ := p.back a
  have t := sub _ (p.shift a) b
  rwa [e] at t

theorem Periodic.orbit_member (p : Periodic w) (h : v∈necklace w) :
    Periodic v ∧ necklace v=necklace w := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨p.shift i,p.same_orbit i⟩

theorem shift_injective {a : ℕ} (p : Periodic w) (q : Periodic v)
    (e : Shift a w=Shift a v) : w=v := by
  have h := Nat.mul_le_mul_right a (Nat.mul_pos p.spec.1 q.spec.1)
  let k := rootLength w*rootLength v*a
  have z : a≤k := by unfold k;omega
  have hw : Shift k w=w := by unfold k;rw [Nat.mul_assoc,p.mul]
  have hv : Shift k v=v := by unfold k;rw [Nat.mul_comm (rootLength w),Nat.mul_assoc,q.mul]
  have t := congrArg (Shift (k-a)) e
  rwa [←shift_sum,←shift_sum,Nat.sub_add_cancel z,hw,hv] at t

#print axioms Periodic.necklace_size
#print axioms Periodic.necklace_load
#print axioms Periodic.same_orbit
#print axioms shift_injective
end
end Valley
