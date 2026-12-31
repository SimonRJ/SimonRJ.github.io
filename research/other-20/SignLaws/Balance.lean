import SchurSign

/-!
# Odd columns are balanced

Multiplication by a homomorphism `ε : G → {1,-1}` permutes the irreducible
characters of a group. On an element with `ε g = -1` it changes the sign of
the value. So the column of `g` has as many negative as positive entries.
-/
noncomputable section
open Equiv
namespace SignLaws

/-- The irreducible complex characters of a group, as functions. -/
def Irr (G : Type) [Group G] : Set (G → ℂ) :=
  {χ | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ G V),
    IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule ∧ ∀ g, χ g = LinearMap.trace ℂ V (ρ g)}

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Mathlib's simple modules, described by invariant subspaces. -/
theorem subspaces_of_simple (ρ : Representation ℂ G V)
    (si : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule) :
    Nontrivial V ∧
      ∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  have so := ρ.mapSubmodule.isSimpleOrder_iff.mpr si
  have key : ∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    have hm : U ∈ ρ.invtSubmodule := ρ.mem_invtSubmodule.mpr (fun g x hx => hU g x hx)
    rcases so.eq_bot_or_eq_top ⟨U,hm⟩ with h|h
    · exact .inl (congrArg Subtype.val h)
    · exact .inr (congrArg Subtype.val h)
  refine ⟨?_,key⟩
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨x,y,hxy⟩ := so.toNontrivial
  exact hxy (Subtype.ext (Subsingleton.elim _ _))

/-- The product of a representation with a character of order two. -/
def twist (ε : G →* ℤˣ) (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := ((ε g : ℤ) : ℂ) • ρ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul,map_mul,Units.val_mul,Int.cast_mul,smul_mul_smul_comm]

theorem twist_apply (ε : G →* ℤˣ) (ρ : Representation ℂ G V) (g : G) :
    twist ε ρ g = ((ε g : ℤ) : ℂ) • ρ g := rfl

theorem unit_square (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

theorem twist_simple (ε : G →* ℤˣ) (ρ : Representation ℂ G V)
    (si : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule) :
    IsSimpleModule (MonoidAlgebra ℂ G) (twist ε ρ).asModule := by
  obtain ⟨nt,key⟩ := subspaces_of_simple ρ si
  refine OPAC038.Schur.simple_of_subspaces _ nt (fun U hU => key U fun g x hx => ?_)
  have h := U.smul_mem ((ε g : ℤ) : ℂ) (hU g x hx)
  rwa [twist_apply,LinearMap.smul_apply,smul_smul,unit_square,one_smul] at h

theorem twist_mem (ε : G →* ℤˣ) {χ : G → ℂ} (h : χ ∈ Irr G) :
    (fun g => ((ε g : ℤ) : ℂ) * χ g) ∈ Irr G := by
  obtain ⟨V,ad,mo,fd,ρ,si,tr⟩ := h
  refine ⟨V,ad,mo,fd,twist ε ρ,twist_simple ε ρ si,fun g => ?_⟩
  show _ * χ g = _
  rw [twist_apply,map_smul,smul_eq_mul,tr]

/-- Multiplication by `ε` matches the irreducible characters with a negative
value at `g` and those with a positive value at `g`. -/
def signSwap (ε : G →* ℤˣ) {g : G} (hg : ε g = -1) :
    {χ : G → ℂ // χ ∈ Irr G ∧ (χ g).re < 0} ≃ {χ : G → ℂ // χ ∈ Irr G ∧ 0 < (χ g).re} where
  toFun χ := ⟨fun x => ((ε x : ℤ) : ℂ) * χ.1 x,twist_mem ε χ.2.1,by simpa [hg] using χ.2.2⟩
  invFun χ := ⟨fun x => ((ε x : ℤ) : ℂ) * χ.1 x,twist_mem ε χ.2.1,by simpa [hg] using χ.2.2⟩
  left_inv χ := Subtype.ext (funext fun x => by
    show ((ε x : ℤ) : ℂ) * (((ε x : ℤ) : ℂ) * χ.1 x) = χ.1 x
    rw [← mul_assoc,unit_square,one_mul])
  right_inv χ := Subtype.ext (funext fun x => by
    show ((ε x : ℤ) : ℂ) * (((ε x : ℤ) : ℂ) * χ.1 x) = χ.1 x
    rw [← mul_assoc,unit_square,one_mul])

/-- The column of an odd permutation has as many negative as positive entries. -/
theorem odd_column {n : ℕ} {g : Perm (Fin n)} (hg : Perm.sign g = -1) :
    Nat.card {χ : Perm (Fin n) → ℂ // χ ∈ Irr (Perm (Fin n)) ∧ (χ g).re < 0} =
      Nat.card {χ : Perm (Fin n) → ℂ // χ ∈ Irr (Perm (Fin n)) ∧ 0 < (χ g).re} :=
  Nat.card_congr (signSwap Perm.sign hg)

end SignLaws
