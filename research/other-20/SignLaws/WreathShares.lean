import SignLaws.ColourRows
import SignLaws.WreathZero

/-!
# Every share of signs for wreath products

For a finite group `G`, a number `a` with `0 < a < 1` and large `n` the wreath product of `G`
with the symmetric group has an irreducible representation with real traces, whose trace is
negative on a share of the classes close to `a` and zero on a small share. The same holds for
the signed permutations with an even number of minus signs.
-/
noncomputable section
open Filter Topology Real Finset Equiv
open scoped Classical
namespace SignLaws.Wreath
open OPAC038 OPAC038.SignCharacter OPAC038.Limit Colours

/-! ## Representations pulled back from the symmetric group -/

/-- The value of a row at a class of a group above the symmetric group. -/
def aboveRow {Γ : Type} [Group Γ] {n : ℕ} (pr : Γ →* Perm (Fin n)) (row : List ℕ)
    (D : ConjClasses Γ) : ℤ := classValue n row (ConjClasses.map pr D)

theorem aboveRow_mk {Γ : Type} [Group Γ] {n : ℕ} (pr : Γ →* Perm (Fin n)) (row : List ℕ) (g : Γ) :
    aboveRow pr row (ConjClasses.mk g) = Character.value n row (profile (pr g)) := by
  change Character.value n row (profile (representative (ConjClasses.mk (pr g)))) = _
  rw [class_profile]

/-- Lower bounds for the two shares give the representation. -/
theorem pulled {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ} (n0 : 0 < n) (pr : Γ →* Perm (Fin n))
    (hp : Function.Surjective pr) {row : List ℕ} (hv : Reduction.Valid n row) {a δ ε : ℝ}
    (h1 : a - δ < (Nat.card {D // aboveRow pr row D < 0} : ℝ)/Nat.card (ConjClasses Γ))
    (h2 : 1 - a - δ < (Nat.card {D // 0 < aboveRow pr row D} : ℝ)/Nat.card (ConjClasses Γ))
    (hδ : 2*δ ≤ ε) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ Γ V),
      IsSimpleModule (MonoidAlgebra ℂ Γ) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses Γ // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) / Nat.card (ConjClasses Γ) - a| < ε ∧
      (Nat.card {C : ConjClasses Γ // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) / Nat.card (ConjClasses Γ) < ε := by
  haveI : Nonempty (ConjClasses Γ) := ⟨ConjClasses.mk 1⟩
  haveI : Finite (ConjClasses Γ) := Finite.of_surjective _ ConjClasses.mk_surjective
  have sh := shares_of_bounds (aboveRow pr row) h1 h2 hδ
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := Hopkins.trace_realisation n0 hv
  have cl (C : ConjClasses Γ) (g : Γ) (hg : ConjClasses.mk g = C) :
      LinearMap.trace ℂ V ((ρ.comp pr) g) = (aboveRow pr row C : ℂ) := by
    subst hg
    rw [aboveRow_mk]
    exact tr (pr g)
  refine ⟨V,ad,mo,fd,ρ.comp pr,pull_simple pr hp ρ si,
    fun g => by rw [cl _ g rfl,Complex.intCast_im],?_,?_⟩
  · have eq : (fun C : ConjClasses Γ => ∀ g, ConjClasses.mk g = C →
        (LinearMap.trace ℂ V ((ρ.comp pr) g)).re < 0) = (fun C => aboveRow pr row C < 0) := by
      funext C
      apply propext
      constructor
      · intro h
        obtain ⟨g,hg⟩ := ConjClasses.mk_surjective C
        have := h g hg
        rw [cl C g hg,Complex.intCast_re] at this
        exact_mod_cast this
      · intro h g hg
        rw [cl C g hg,Complex.intCast_re]
        exact_mod_cast h
    rw [eq]
    exact sh.1
  · have eq : (fun C : ConjClasses Γ => ∀ g, ConjClasses.mk g = C →
        LinearMap.trace ℂ V ((ρ.comp pr) g) = 0) = (fun C => aboveRow pr row C = 0) := by
      funext C
      apply propext
      constructor
      · intro h
        obtain ⟨g,hg⟩ := ConjClasses.mk_surjective C
        have := h g hg
        rw [cl C g hg] at this
        exact_mod_cast this
      · intro h g hg
        rw [cl C g hg]
        exact_mod_cast h
    rw [eq]
    exact sh.2

/-! ## The classes as tuples -/

section Tuples
variable {G : Type} [Group G] [Fintype (ConjClasses G)] {n : ℕ}

/-- The number of classes of `G`. -/
abbrev col (G : Type) [Group G] [Fintype (ConjClasses G)] : ℕ := Fintype.card (ConjClasses G)

/-- The number belonging to a class of `G`. -/
abbrev idx (C : ConjClasses G) : Fin (col G) := Fintype.equivFin _ C

/-- The tuple that belongs to a class of the wreath product. -/
def tup (C : ConjClasses (Wr G n)) : Fin (col G) → (ℕ → ℕ) :=
  fun i => (classes C).1 ((Fintype.equivFin _).symm i)

theorem tup_idx (C : ConjClasses (Wr G n)) (D : ConjClasses G) :
    tup C (idx D) = (classes C).1 D := by
  unfold tup idx; rw [Equiv.symm_apply_apply]

theorem tot_eq (C : ConjClasses (Wr G n)) (k : ℕ) : tot (tup C) k = ∑ D, (classes C).1 D k :=
  Fintype.sum_equiv (Fintype.equivFin _).symm _ _ fun _ => rfl

theorem tot_tup (x : Wr G n) : tot (tup (ConjClasses.mk x)) = profile x.right := by
  funext k
  rw [tot_eq,classes_mk,count_total]

theorem tup_mem (C : ConjClasses (Wr G n)) : tup C ∈ tuples (col G) n := by
  rw [mem_tuples]
  have := (classes C).2
  simp_rw [← tot_eq] at this
  exact this

theorem tup_injective : Function.Injective (tup (G:=G) (n:=n)) := by
  intro C D h
  apply classes.injective
  apply Subtype.ext
  funext E
  rw [← tup_idx,← tup_idx,h]

theorem tup_surjective {F : Fin (col G) → (ℕ → ℕ)} (h : F ∈ tuples (col G) n) :
    ∃ C : ConjClasses (Wr G n), tup C = F := by
  have p := mem_tuples.mp h
  let H : ConjClasses G → ℕ → ℕ := fun D => F (idx D)
  have hH : Profile n fun k => ∑ D, H D k := by
    have e : (fun k => ∑ D, H D k) = fun k => ∑ i, F i k := by
      funext k
      exact Fintype.sum_equiv (Fintype.equivFin _) _ _ fun _ => rfl
    rw [e]; exact p
  obtain ⟨C,hC⟩ := classes.surjective (⟨H,hH⟩ : {F : ConjClasses G → ℕ → ℕ // Profile n fun k => ∑ C, F C k})
  refine ⟨C,?_⟩
  unfold tup
  rw [hC]
  funext i
  show F (Fintype.equivFin _ ((Fintype.equivFin _).symm i)) = F i
  rw [Equiv.apply_symm_apply]

/-- Counting classes is counting tuples. -/
theorem class_num (P : (Fin (col G) → (ℕ → ℕ)) → Prop) :
    Nat.card {C : ConjClasses (Wr G n) // P (tup C)} = num (col G) n P := by
  rw [num_eq,← Fintype.card_coe,← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun C => ⟨tup C.1,mem_filter.mpr ⟨tup_mem _,C.2⟩⟩) ⟨?_,?_⟩)
  · intro C D h
    exact Subtype.ext (tup_injective (Subtype.mk.inj h))
  · rintro ⟨F,hF⟩
    obtain ⟨a,b⟩ := mem_filter.mp hF
    obtain ⟨C,rfl⟩ := tup_surjective a
    exact ⟨⟨C,b⟩,rfl⟩

theorem all_num : Nat.card (ConjClasses (Wr G n)) = Growth.coloured (col G) n := by
  have := class_num (G:=G) (n:=n) (fun _ => True)
  rw [num_eq,filter_true_of_mem fun _ _ => trivial,tuples_card] at this
  rw [← this]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial).symm

theorem aboveRow_tup (row : List ℕ) (C : ConjClasses (Wr G n)) :
    aboveRow (proj G n) row C = Character.value n row (tot (tup C)) := by
  obtain ⟨x,rfl⟩ := ConjClasses.mk_surjective C
  rw [aboveRow_mk,tot_tup]; rfl

end Tuples

theorem col_pos (G : Type) [Group G] [Fintype (ConjClasses G)] : 0 < col G :=
  Fintype.card_pos_iff.mpr ⟨ConjClasses.mk 1⟩

/-- Every share of signs for the wreath products. -/
theorem wreath_shares (G : Type) [Group G] [Finite G] {a : ℝ} (h0 : 0 < a) (h1 : a < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Wr G n) V),
      IsSimpleModule (MonoidAlgebra ℂ (Wr G n)) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (Wr G n) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) / Nat.card (ConjClasses (Wr G n)) - a| < ε ∧
      (Nat.card {C : ConjClasses (Wr G n) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) / Nat.card (ConjClasses (Wr G n)) < ε := by
  haveI : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI := Fintype.ofFinite (ConjClasses G)
  filter_upwards [colour_rows (col_pos G) h0 h1 (ε/2) (by linarith),eventually_gt_atTop 0]
    with n hn n0
  obtain ⟨row,hv,b1,b2⟩ := hn
  refine pulled n0 (proj G n) (proj_surjective G n) hv (δ:=ε/2) ?_ ?_ (by linarith)
  · simp_rw [aboveRow_tup]
    rwa [class_num (fun F => Character.value n row (tot F) < 0),all_num]
  · simp_rw [aboveRow_tup]
    rwa [class_num (fun F => 0 < Character.value n row (tot F)),all_num]

end SignLaws.Wreath
