import SignLaws.ColouredGap
import SignLaws.Clifford
import Mathlib.GroupTheory.GroupAction.CardCommute

/-!
# The classes of a subgroup of index two

The kernel of a sign has at least half as many classes as the whole group, and above each
class of the group lie at most two classes of the kernel.
-/
noncomputable section
open Function
open scoped Classical
namespace SignLaws.IndexTwo

variable {Γ : Type} [Group Γ] [Finite Γ] (ε : Γ →* ℤˣ)

/-- The class of the group that contains a class of the kernel. -/
def full : ConjClasses ε.ker → ConjClasses Γ := ConjClasses.map ε.ker.subtype

variable {ε}

theorem odd_div {g h : Γ} (hg : ε g ≠ 1) (hh : ε h ≠ 1) : ε (g*h⁻¹) = 1 := by
  have a := (Int.units_eq_one_or (ε g)).resolve_left hg
  have b := (Int.units_eq_one_or (ε h)).resolve_left hh
  rw [map_mul,map_inv,a,b]; decide

/-- An odd element that commutes with `x`, if there is one. -/
def odd (ε : Γ →* ℤˣ) (x : Γ) : Γ := if h : ∃ s, Commute x s ∧ ε s ≠ 1 then h.choose else 1

theorem odd_spec {x y : Γ} (h : Commute x y) (hy : ε y ≠ 1) :
    Commute x (odd ε x) ∧ ε (odd ε x) ≠ 1 := by
  have e : ∃ s, Commute x s ∧ ε s ≠ 1 := ⟨y,h,hy⟩
  unfold odd
  rw [dif_pos e]
  exact e.choose_spec

/-- Make the second member of a commuting pair even. -/
def even (ε : Γ →* ℤˣ) (x y : Γ) : Γ := if ε y = 1 then y else y*(odd ε x)⁻¹

theorem even_spec {x y : Γ} (h : Commute x y) :
    Commute x (even ε x y) ∧ ε (even ε x y) = 1 := by
  unfold even
  split_ifs with c
  · exact ⟨h,c⟩
  · have o := odd_spec h c
    exact ⟨h.mul_right o.1.inv_right,odd_div c o.2⟩

theorem even_inj {x y z : Γ} (h : (ε y = 1) ↔ (ε z = 1)) (e : even ε x y = even ε x z) :
    y = z := by
  unfold even at e
  by_cases c : ε y = 1
  · rwa [if_pos c,if_pos (h.mp c)] at e
  · rw [if_neg c,if_neg (fun k => c (h.mpr k))] at e
    exact mul_right_cancel e

theorem classes_le : Nat.card (ConjClasses Γ) ≤ 2 * Nat.card (ConjClasses ε.ker) := by
  let T := {p : Γ × Γ // Commute p.1 p.2}
  let U := {p : ε.ker × ε.ker // Commute p.1 p.2}
  let f : T → (Prop × Prop) × U := fun p =>
    let y := even ε p.1.1 p.1.2
    have hy := even_spec (ε:=ε) p.2
    let x := even ε y p.1.1
    have hx := even_spec (ε:=ε) hy.1.symm
    ((ε p.1.2 = 1,ε p.1.1 = 1),⟨(⟨x,hx.2⟩,⟨y,hy.2⟩),Subtype.ext hx.1.symm⟩)
  have inj : Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ e
    have a : (ε y = 1) = (ε y' = 1) := congrArg (fun z => z.1.1) e
    have b : (ε x = 1) = (ε x' = 1) := congrArg (fun z => z.1.2) e
    have c : even ε (even ε x y) x = even ε (even ε x' y') x' :=
      congrArg (fun z => (z.2.1.1 : Γ)) e
    have d : even ε x y = even ε x' y' := congrArg (fun z => (z.2.1.2 : Γ)) e
    rw [← d] at c
    have xe := even_inj (iff_of_eq b) c
    subst xe
    have ye := even_inj (iff_of_eq a) d
    subst ye
    rfl
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=Prop),Fintype.card_prop,
    card_comm_eq_card_conjClasses_mul_card,card_comm_eq_card_conjClasses_mul_card] at le
  by_cases s : ∃ t, ε t ≠ 1
  · obtain ⟨t,ht⟩ := s
    have big : 2 * Nat.card ε.ker ≤ Nat.card Γ := by
      have := Nat.card_le_card_of_injective
        (fun p : Bool × ε.ker => if p.1 then (p.2:Γ) else p.2*t) (by
          rintro ⟨a,g⟩ ⟨b,h⟩ e
          have hg : ε g = 1 := g.2
          have hh : ε h = 1 := h.2
          cases a <;> cases b <;> simp at e
          · rw [e]
          · exact absurd (by have := congrArg ε e; rwa [map_mul,hg,hh,one_mul] at this) ht
          · exact absurd (by have := congrArg ε e; rw [map_mul,hg,hh,one_mul] at this; exact this.symm) ht
          · rw [e])
      rwa [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at this
    have pos : 0 < Nat.card ε.ker := Nat.card_pos
    have a := (Nat.mul_le_mul_left (Nat.card (ConjClasses Γ)) big).trans le
    nlinarith
  · push_neg at s
    have : Surjective (full ε) := by
      rintro ⟨x⟩
      exact ⟨ConjClasses.mk ⟨x,s x⟩,rfl⟩
    have := Nat.card_le_card_of_surjective _ this
    omega

theorem over_le (B : ConjClasses Γ → Prop) :
    Nat.card {D // B (full ε D)} ≤ 2 * Nat.card {C // B C} := by
  let r (C : ConjClasses Γ) : Γ := Quotient.out C
  have hr (h : ε.ker) : IsConj (r (full ε (ConjClasses.mk h))) (h:Γ) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq _)
  let q (D : ConjClasses ε.ker) : Prop :=
    ∃ h : ε.ker, ConjClasses.mk h = D ∧ ∃ g, ε g = 1 ∧ g * r (full ε D) * g⁻¹ = h
  let f : {D // B (full ε D)} → Prop × {C // B C} := fun D => (q D.1,⟨full ε D.1,D.2⟩)
  have inj : Injective f := by
    rintro ⟨D,hD⟩ ⟨D',hD'⟩ e
    simp only [f,Prod.mk.injEq,Subtype.mk.injEq] at e
    obtain ⟨a,b⟩ := e
    apply Subtype.ext
    change D = D'
    have join {h h' : ε.ker} {g g' : Γ} {x : Γ} (e1 : g*x*g⁻¹ = h) (e2 : g'*x*g'⁻¹ = h')
        (k : ε (g'*g⁻¹) = 1) : ConjClasses.mk h = ConjClasses.mk h' := by
      rw [ConjClasses.mk_eq_mk_iff_isConj,isConj_iff]
      refine ⟨⟨g'*g⁻¹,k⟩,Subtype.ext ?_⟩
      change g'*g⁻¹*h*(g'*g⁻¹)⁻¹ = h'
      rw [← e1,← e2]; group
    by_cases t : q D
    · obtain ⟨h,rfl,g,hg,e1⟩ := t
      obtain ⟨h',rfl,g',hg',e2⟩ := a.mp ⟨h,rfl,g,hg,e1⟩
      rw [← b] at e2
      exact join e1 e2 (by rw [map_mul,map_inv,hg,hg']; rfl)
    · have t' := fun k => t (a.mpr k)
      obtain ⟨h,rfl⟩ := ConjClasses.exists_rep D
      obtain ⟨h',rfl⟩ := ConjClasses.exists_rep D'
      obtain ⟨g,e1⟩ := isConj_iff.mp (hr h)
      obtain ⟨g',e2⟩ := isConj_iff.mp (hr h')
      have o : ε g ≠ 1 := fun k => t ⟨h,rfl,g,k,e1⟩
      have o' : ε g' ≠ 1 := fun k => t' ⟨h',rfl,g',k,e2⟩
      rw [← b] at e2
      exact join e1 e2 (odd_div o' o)
  have le := Nat.card_le_card_of_injective f inj
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α:=Prop),Fintype.card_prop] at le

end SignLaws.IndexTwo
