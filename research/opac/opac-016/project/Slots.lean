import BinaryWords

/-!
Split colors into labels. A primitive color gives a label of its own bidegree.
If its load is odd there is a second label of twice the bidegree.
Every odd-degree label has capacity one, all other labels are unrestricted.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ}

def allColors (n : ℕ) : Finset Color :=
  (range (n+2)).biUnion fun r => (range (n+2)).biUnion fun j => colors r j

theorem mem_allColors {c : Color} :
    c∈allColors n ↔ c.val.card≤n+1 := by
  constructor
  · intro h
    obtain ⟨r,hr,t⟩ := mem_biUnion.mp h
    obtain ⟨_,_,m⟩ := mem_biUnion.mp t
    rw [(mem_colors.mp m).1]
    exact Nat.le_of_lt_succ (mem_range.mp hr)
  intro h
  have l : load c.val≤c.val.card := card_filter_le _ _
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (show c.val.card<n+2 by omega),
    mem_biUnion.mpr ⟨_,mem_range.mpr (show load c.val<n+2 by omega),mem_colors.mpr ⟨rfl,rfl⟩⟩⟩

abbrev Label := Color × Bool

namespace Label

def valid (l : Label) := l.2 = true → load l.1.val%2=1
def length (l : Label) := if l.2 then 2*l.1.val.card else l.1.val.card
def degree (l : Label) := if l.2 then 2*load l.1.val else load l.1.val

theorem bound (l : Label) : 0<length l ∧ degree l ≤ length l := by
  have h : load l.1.val≤l.1.val.card := card_filter_le _ _
  have t := Color.positive l.1
  unfold length degree
  split <;> omega

end Label

def slots (n : ℕ) : Finset Label :=
  (allColors n ×ˢ (univ : Finset Bool)).filter (fun l => l.valid ∧ l.length≤n+1)

theorem mem_slots {l : Label} : l ∈ slots n ↔ l.valid ∧ l.length≤n+1 := by
  rw [slots,mem_filter,mem_product,mem_allColors]
  refine ⟨fun h => h.2,fun h => ⟨⟨?_,mem_univ _⟩,h⟩⟩
  have t := h.2
  unfold Label.length at t
  split at t <;> omega

def useOf (B : Multiset Color) (l : Label) :=
  if l.2 then l.1.paired (B.count l.1) else l.1.simple (B.count l.1)

def Allowed (n : ℕ) (f : Label → ℕ) :=
  (∀ l, l∉slots n → f l=0) ∧ (∀ l, l.degree%2=1 → f l≤1)

theorem count_le_mass (B : Multiset Color) (c : Color) :
    B.count c*c.val.card≤mass B := by
  by_cases m : c∈B.toFinset
  · exact single_le_sum (f:=fun c => B.count c*c.val.card) (fun _ _ => Nat.zero_le _) m
  rw [Multiset.count_eq_zero_of_not_mem (fun h => m (Multiset.mem_toFinset.mpr h)),zero_mul]
  exact Nat.zero_le _

theorem use_count (B : Multiset Color) (c : Color) :
    useOf B (c,false)+2*useOf B (c,true) = B.count c := c.split _

theorem use_allowed (B : Multiset Color) (h : mass B=n+1) : Allowed n (useOf B) := by
  constructor
  · rintro ⟨c,b⟩ out
    have t:=count_le_mass B c
    rw [h] at t
    have z:=use_count B c
    by_contra neq
    apply out
    rw [mem_slots]
    cases b
    · have lo : 1≤B.count c := by omega
      have u:=Nat.mul_le_mul_right c.val.card lo
      exact ⟨by simp [Label.valid],show c.val.card≤n+1 by omega⟩
    · have lo : 2≤B.count c := by omega
      have u:=Nat.mul_le_mul_right c.val.card lo
      refine ⟨?_,show 2*c.val.card≤n+1 by omega⟩
      change true=true → load c.val%2=1
      simp only [useOf,Color.paired,if_true] at neq
      split at neq <;> omega
  rintro ⟨c,b⟩ odd
  cases b
  · change load c.val%2=1 at odd
    change c.simple (B.count c)≤1
    unfold Color.simple
    split <;> omega
  change (2*load c.val)%2=1 at odd
  omega

def recover (n : ℕ) (f : Label → ℕ) : Multiset Color :=
  (allColors n).val.bind fun c => Multiset.replicate (f (c,false)+2*f (c,true)) c

theorem recover_count (f : Label → ℕ) (h : Allowed n f) (c : Color) :
    (recover n f).count c=f (c,false)+2*f (c,true) := by
  rw [recover,Multiset.count_bind]
  change (∑ d ∈ allColors n, Multiset.count c (Multiset.replicate (f (d,false)+2*f (d,true)) d))=_
  simp_rw [Multiset.count_replicate]
  rw [sum_ite_eq']
  split
  · rfl
  rename_i out
  have t (b : Bool) : f (c,b)=0 := by
    apply h.1
    intro m
    exact out (mem_product.mp (mem_filter.mp m).1).1
  rw [t,t]
  rfl

theorem recover_use (B : Multiset Color) (h : mass B=n+1) : recover n (useOf B)=B := by
  apply Multiset.ext.mpr
  intro c
  rw [recover_count _ (use_allowed B h),use_count]

theorem use_recover (f : Label → ℕ) (h : Allowed n f) : useOf (recover n f)=f := by
  funext l
  obtain ⟨c,b⟩ := l
  by_cases even : load c.val%2=0
  · have t : f (c,true)=0 := by
      apply h.1
      intro m
      have e : load c.val%2=1 := (mem_slots.mp m).1 rfl
      omega
    cases b <;> simp [useOf,Color.paired,Color.simple,even,recover_count _ h,t]
  have t : f (c,false) ≤ 1 := h.2 _ (show load c.val%2=1 by omega)
  cases b <;> simp only [useOf,Color.paired,Color.simple,even,recover_count _ h,if_true,
    Bool.false_eq_true,if_false] <;> omega

theorem sum_use (B : Multiset Color) (h : Allowed n (useOf B)) (g : Label → ℕ → ℕ)
    (hz : ∀ l, g l 0=0) :
    ∑ l ∈ slots n, g l (useOf B l) =
      ∑ c ∈ B.toFinset, (g (c,false) (useOf B (c,false)) + g (c,true) (useOf B (c,true))) := by
  have t : B.toFinset ⊆ allColors n := by
    intro c m
    by_contra out
    have z (b : Bool) : useOf B (c,b)=0 := by
      apply h.1
      intro inside
      exact out (mem_product.mp (mem_filter.mp inside).1).1
    have p:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp m)
    rw [←use_count,z,z] at p
    omega
  have s : slots n ⊆ allColors n ×ˢ univ := filter_subset _ _
  rw [sum_subset s (fun l _ out => by rw [h.1 l out,hz]),sum_product]
  simp_rw [Fintype.sum_bool]
  conv_lhs => arg 2;ext c;rw [add_comm]
  symm
  apply sum_subset t
  intro c _ out
  have e := Multiset.count_eq_zero_of_not_mem (fun h => out (Multiset.mem_toFinset.mpr h))
  have z := use_count B c
  rw [e] at z
  rw [show useOf B (c,false)=0 by omega,show useOf B (c,true)=0 by omega,hz,hz,add_zero]

def slotMass (n : ℕ) (f : Label → ℕ) := ∑ l ∈ slots n, f l * l.length
def slotCharge (n : ℕ) (f : Label → ℕ) := ∑ l ∈ slots n, f l * l.degree
def slotType (n : ℕ) (f : Label → ℕ) (d : ℕ) :=
  ∑ l ∈ slots n, if l.length=d then f l else 0

theorem use_statistics (B : Multiset Color) (h : Allowed n (useOf B)) :
    slotMass n (useOf B)=mass B ∧ slotCharge n (useOf B)=charge B ∧
    slotType n (useOf B)=multiplicities B := by
  have product (c : Color) (x : ℕ) :
      useOf B (c,false)*x + useOf B (c,true)*(2*x) = B.count c*x := by
    rw [←mul_assoc (useOf B (c,true)),mul_comm (useOf B (c,true)),←add_mul,use_count]
  constructor
  · rw [slotMass,sum_use B h (fun l a => a*l.length) (fun _ => zero_mul _)]
    exact sum_congr rfl (fun c _ => product c c.val.card)
  constructor
  · rw [slotCharge,sum_use B h (fun l a => a*l.degree) (fun _ => zero_mul _)]
    exact sum_congr rfl (fun c _ => product c (load c.val))
  funext d
  rw [slotType,sum_use B h (fun l a => if l.length=d then a else 0) (fun _ => by simp)]
  rfl

abbrev Assignment (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :=
  { f : Label → ℕ // Allowed n f ∧ slotMass n f=n+1 ∧ slotCharge n f=k ∧ slotType n f=m }

def assignmentEquiv (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    PaletteAt n m k ≃ Assignment n m k where
  toFun B :=
    ⟨useOf B.val,by
      have h:=use_allowed _ B.property.1
      obtain ⟨a,b,c⟩ := use_statistics _ h
      rw [a,b,c]
      exact ⟨h,B.property⟩⟩
  invFun f :=
    ⟨recover n f.val,by
      have h := use_recover _ f.property.1
      have a : Allowed n (useOf (recover n f.val)) := h.symm ▸ f.property.1
      obtain ⟨a,b,c⟩ := use_statistics _ a
      rw [h] at a b c
      rw [←a,←b,←c]
      exact f.property.2⟩
  left_inv B := Subtype.ext (recover_use _ B.property.1)
  right_inv f := Subtype.ext (use_recover _ f.property.1)

def labelEquiv (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    SignedMask (fun σ : Perm n => cycles σ=m) k ≃ Assignment n m k :=
  (necklaceEquiv n m k).trans (assignmentEquiv n m k)

#print axioms recover_use
#print axioms use_recover
#print axioms use_statistics
#print axioms assignmentEquiv
#print axioms labelEquiv
end
end Valley
