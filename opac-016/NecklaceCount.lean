import NecklaceBag

/-!
The necklace model of the raw rows. For an odd-load necklace with b copies,
exactly b % 2 of the copies remain single and b / 2 pairs give doubled cycles.
For an even-load necklace all b remain single.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem sum_expand (B : Multiset Color) (f : Stream → ℕ) :
    (∑ w ∈ (expand B).toFinset, f w) =
      ∑ c ∈ B.toFinset, ∑ w ∈ c.val, f w := by
  have eq : (expand B).toFinset = B.toFinset.biUnion (fun c => c.val) := by
    ext w
    simp only [Multiset.mem_toFinset,expand,Multiset.mem_bind,mem_biUnion,mem_val]
  rw [eq]
  apply sum_biUnion
  intro c _ d _ neq
  exact disjoint_left.mpr (fun _ h h' => neq (Color.unique h h'))

def mass (B : Multiset Color) :=
  ∑ c ∈ B.toFinset, B.count c * c.val.card

def charge (B : Multiset Color) :=
  ∑ c ∈ B.toFinset, B.count c * load c.val

theorem size_expand (B : Multiset Color) : (expand B).card=mass B := by
  rw [expand,Multiset.card_bind,sum_multiset_map_count]
  simp only [Function.comp_apply,smul_eq_mul,←card_def,mass]

theorem charge_expand (B : Multiset Color) : firstOnes (expand B) = charge B := by
  have eq : firstOnes (expand B) = (B.map (fun c => load c.val)).sum := by
    induction B using Multiset.induction_on with
    | empty => simp [expand,firstOnes]
    | cons c B ih =>
      rw [firstOnes,expand,Multiset.cons_bind,Multiset.countP_add,Multiset.map_cons,
          Multiset.sum_cons]
      rw [firstOnes,expand] at ih
      rw [ih,Multiset.countP_eq_card_filter,←filter_val,←card_def]
      rfl
  rw [eq,sum_multiset_map_count]
  simp only [smul_eq_mul,charge]

namespace Color

def simple (c : Color) (b : ℕ) := if load c.val%2=0 then b else b%2
def paired (c : Color) (b : ℕ) := if load c.val%2=0 then 0 else b/2

theorem split (c : Color) (b : ℕ) : simple c b + 2*paired c b = b := by
  unfold simple paired
  split <;> omega

def blocks (c : Color) (b d : ℕ) :=
  (if c.val.card=d then simple c b else 0) +
  (if 2*c.val.card=d then paired c b else 0)

theorem point_formula (c : Color) (B : Multiset Color) (d : ℕ) :
    ∑ w ∈ c.val, points w ((expand B).count w) d = d * blocks c (B.count c) d := by
  let b := B.count c
  let a := (if c.val.card=d then simple c b else 0) +
    (if 2*c.val.card=d then 2*paired c b else 0)
  have f (w : Stream) (hw : w∈c.val) : points w ((expand B).count w) d = a := by
    obtain ⟨p,e⟩ := info hw
    have r : rootLength w=c.val.card := by rw [←p.necklace_size,e]
    have t : ones w=load c.val := by rw [←p.necklace_load,e]
    have u : singles w b = simple c b := by rw [singles,t];rfl
    have z : b-simple c b = 2*paired c b := by have h:=c.split b;omega
    rw [points,expand_count hw,r]
    change (if _ then singles w b else 0) + (if _ then b-singles w b else 0) = _
    rw [u,z]
  rw [sum_congr rfl f,sum_const,smul_eq_mul]
  change c.val.card * a = d * blocks c b d
  unfold a blocks
  rw [mul_add,mul_add]
  congr 1
  · split <;> simp_all only [mul_zero]
  split
  · rename_i e
    rw [←e,mul_left_comm,mul_assoc]
  simp

theorem zero_blocks (c : Color) (b : ℕ) : blocks c b 0=0 := by
  have h:=c.positive
  simp [blocks,h.ne']

end Color

def multiplicities (B : Multiset Color) (d : ℕ) :=
  ∑ c ∈ B.toFinset, c.blocks (B.count c) d

theorem class_expand (B : Multiset Color) : classOf (expand B)=multiplicities B := by
  funext d
  rw [classOf,sum_expand]
  simp_rw [Color.point_formula]
  rw [←mul_sum]
  by_cases h : d=0
  · subst d
    simp [multiplicities,Color.zero_blocks]
  exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)

abbrev PaletteAt (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :=
  {B : Multiset Color // mass B=n+1 ∧ charge B=k ∧ multiplicities B=m}

def statsEquiv (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    PaletteAt n m k ≃ InventoryAt n m k := by
  let f (B : PaletteAt n m k) : InventoryAt n m k :=
    ⟨⟨expand B.val,by rw [size_expand];exact B.property.1,expand_inv _⟩,
      by change firstOnes (expand B.val)=_;rw [charge_expand];exact B.property.2.1,
      by change classOf (expand B.val)=_;rw [class_expand];exact B.property.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro b c e
    exact Subtype.ext (expand_injective (congrArg (fun x => x.val.val) e))
  intro B
  obtain ⟨b,h⟩ := expand_exists _ B.val.property.2
  refine ⟨⟨b,?_⟩,Subtype.ext (Subtype.ext h)⟩
  rw [←size_expand,←charge_expand,←class_expand,h]
  exact ⟨B.val.property.1,B.property⟩

def necklaceEquiv (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    SignedMask (fun σ : Perm n => cycles σ=m) k ≃ PaletteAt n m k :=
  (classEquiv n m k).trans (statsEquiv n m k).symm

local instance paletteFinite (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    Fintype (PaletteAt n m k) := Fintype.ofEquiv _ (necklaceEquiv n m k)

def necklaceCount (n : ℕ) (m : ℕ → ℕ) (k : ℕ) := Fintype.card (PaletteAt n m k)

theorem signed_eq_necklace (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    signedRow n m k = necklaceCount n m k := by
  rw [signed_eq_raw]
  exact congrArg Nat.cast (Fintype.card_congr (necklaceEquiv n m k))

theorem problem_necklace : Problem ↔
    ∀ n m, Partition n m → ∃ a : ℕ → ℤ, Band.Unimodal a ∧
      a 0 = necklaceCount n m 0 ∧
      (∀ k, a (k+1)+a k = necklaceCount n m (k+1)) := by
  rw [problem_iff]
  simp_rw [signed_eq_necklace]

#print axioms size_expand
#print axioms charge_expand
#print axioms class_expand
#print axioms necklaceEquiv
#print axioms signed_eq_necklace
#print axioms problem_necklace
end
end Valley
