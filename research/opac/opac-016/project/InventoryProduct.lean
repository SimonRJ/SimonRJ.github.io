import Slots
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
Finite Euler product with exponents (charge, cycle multiplicities).
Only exponents of total cycle mass n+1 will be read, so each unrestricted
geometric sum may be truncated at n+1 copies without affecting the answer.
-/
namespace Valley
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {n k : ℕ} {m : ℕ → ℕ}

abbrev Profile := ℕ × (ℕ → ℕ)
abbrev Series := AddMonoidAlgebra ℕ Profile

def atom (r j b : ℕ) : Profile := (b*j,fun d => if r=d then b else 0)
def powers (n j : ℕ) := if j%2=1 then range 2 else range (n+2)

def factor (n r j : ℕ) : Series :=
  ∑ b ∈ powers n j, AddMonoidAlgebra.single (atom r j b) 1

def inventoryProduct (n : ℕ) : Series :=
  ∏ l ∈ slots n, factor n l.length l.degree

def choices (n : ℕ) := (slots n).pi (fun l => powers n l.degree)
abbrev Plan (n : ℕ) := (l : Label) → l∈slots n → ℕ

def profileOf {n : ℕ} (p : Plan n) : Profile :=
  ∑ x ∈ (slots n).attach, atom x.val.length x.val.degree (p x.val x.property)

def plansAt (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :=
  (choices n).filter fun p => profileOf p=(k,m)

theorem inventory_expansion (n : ℕ) :
    inventoryProduct n = ∑ p ∈ choices n, AddMonoidAlgebra.single (profileOf p) 1 := by
  rw [inventoryProduct]
  unfold factor
  rw [prod_sum]
  apply sum_congr rfl
  intro p _
  rw [AddMonoidAlgebra.prod_single,prod_const_one]
  rfl

theorem coefficient_plans (n : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    inventoryProduct n (k,m) = (plansAt n m k).card := by
  rw [inventory_expansion,plansAt,card_filter]
  refine (Finsupp.finset_sum_apply (choices n)
    (fun p => AddMonoidAlgebra.single (profileOf p) (1:ℕ)) (k,m)).trans ?_
  apply sum_congr rfl
  intro p _
  exact AddMonoidAlgebra.single_apply

theorem mass_from_type (n : ℕ) (f : Label → ℕ) :
    ∑ d ∈ range (n+2), d*slotType n f d = slotMass n f := by
  simp only [slotType,mul_sum]
  rw [sum_comm,slotMass]
  apply sum_congr rfl
  intro l hl
  have e : l.length∈range (n+2) := mem_range.mpr (Nat.lt_succ_of_le (mem_slots.mp hl).2)
  rw [sum_eq_single_of_mem _ e]
  · rw [if_pos rfl,mul_comm]
  intro d _ ne
  rw [if_neg (Ne.symm ne),mul_zero]

def spread {n : ℕ} (p : Plan n) (l : Label) := if h : l∈slots n then p l h else 0

theorem spread_value (p : Plan n) (l : Label) (h : l∈slots n) :
    spread p l=p l h := dif_pos h

theorem total_spread (p : Plan n) : profileOf p=(slotCharge n (spread p),slotType n (spread p)) := by
  have eq : profileOf p = ∑ l ∈ slots n, atom l.length l.degree (spread p l) := by
    rw [profileOf,←sum_attach (slots n)]
    apply sum_congr rfl
    intro x _
    rw [spread_value p _ x.property]
  rw [eq]
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  rw [Prod.snd_sum]
  funext d
  rw [sum_apply]
  rfl

theorem spread_allowed (p : Plan n) (h : p∈choices n) : Allowed n (spread p) := by
  constructor
  · exact fun l out => dif_neg out
  intro l odd
  by_cases inside : l∈slots n
  · have t:=mem_pi.mp h l inside
    rw [spread_value p _ inside]
    change p l inside∈powers n l.degree at t
    rw [powers,if_pos odd,mem_range] at t
    omega
  rw [spread,dif_neg inside]
  omega

def narrow (n : ℕ) (f : Label → ℕ) : Plan n := fun l _ => f l

theorem spread_narrow {f : Label → ℕ} (h : Allowed n f) : spread (narrow n f)=f := by
  funext l
  unfold spread narrow
  split
  · rfl
  exact (h.1 _ ‹_›).symm

theorem narrow_choice {f : Label → ℕ} (h : Allowed n f) (t : slotMass n f=n+1) :
    narrow n f ∈ choices n := by
  apply mem_pi.mpr
  intro l hl
  change f l∈powers n l.degree
  rw [powers]
  split
  · have z:=h.2 l ‹_›
    exact mem_range.mpr (by omega)
  have e : f l*l.length≤slotMass n f :=
    single_le_sum (f:=fun l => f l*l.length) (fun _ _ => Nat.zero_le _) hl
  have a:=Nat.le_mul_of_pos_right (f l) l.bound.1
  exact mem_range.mpr (by omega)

def plansEquiv (part : Partition n m) (k : ℕ) :
    Assignment n m k ≃ {p // p∈plansAt n m k} where
  toFun f := ⟨narrow n f.val,by
    obtain ⟨a,b,c,d⟩ := f.property
    exact mem_filter.mpr ⟨narrow_choice a b,by rw [total_spread,spread_narrow a,c,d]⟩⟩
  invFun p := ⟨spread p.val,by
    obtain ⟨h,e⟩ := mem_filter.mp p.property
    rw [total_spread,Prod.mk.injEq] at e
    refine ⟨spread_allowed _ h,?_,e⟩
    rw [←mass_from_type,e.2]
    exact part.2.2⟩
  left_inv f := Subtype.ext (spread_narrow f.property.1)
  right_inv p := Subtype.ext (by
    change narrow n (spread p.val)=p.val
    funext l hl
    exact spread_value _ l hl)

/-- The signed permutation count as a coefficient in the label product.
The only mathematical hypothesis is that m is a partition of n+1. -/
theorem signed_product (part : Partition n m) (k : ℕ) :
    signedRow n m k = inventoryProduct n (k,m) := by
  rw [signed_eq_raw,coefficient_plans,←Fintype.card_coe]
  exact congrArg Nat.cast (Fintype.card_congr ((labelEquiv n m k).trans (plansEquiv part k)))

theorem problem_product : Problem ↔
    ∀ n m, Partition n m → ∃ a : ℕ → ℤ, Band.Unimodal a ∧
      a 0 = inventoryProduct n (0,m) ∧
      (∀ k, a (k+1)+a k = inventoryProduct n (k+1,m)) := by
  rw [problem_iff]
  apply forall_congr'
  intro n
  apply forall_congr'
  intro m
  apply forall_congr'
  intro h
  simp_rw [signed_product h]

#print axioms inventory_expansion
#print axioms coefficient_plans
#print axioms mass_from_type
#print axioms plansEquiv
#print axioms signed_product
#print axioms problem_product
end
end Valley
