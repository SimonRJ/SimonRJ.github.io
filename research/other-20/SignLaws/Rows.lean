import SignLaws.Levels
import SignLaws.Swap

/-!
# Every share of signs, without zeros

For every `a` with `0 < a < 1` the symmetric groups have irreducible representations
whose share of negative traces tends to `a`, while the share of vanishing traces tends
to zero. The same holds for the alternating groups. Below `1 - 1/e` the rows made of
blocks are used, above one half the rows with two clusters.
-/
noncomputable section
open Equiv Equiv.Perm Filter Topology OPAC038 OPAC038.Limit OPAC038.SignCharacter Real
open scoped Classical
namespace SignLaws
attribute [local instance] Hopkins.Palette.one

theorem exp_small : exp (-1) < 1/2 := by
  have a := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
  have b : exp (-1) * exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have c := exp_pos (-1)
  nlinarith

/-- A row whose shares are close to the wanted ones gives the representation. -/
theorem symmetric_of_row {n : ℕ} (n0 : 0 < n) {r : List ℕ} (hv : OPAC038.Reduction.Valid n r)
    {a ε : ℝ}
    (hn : |(Nat.card {C : Classes n // classValue n r C < 0} : ℝ)/Nat.card (Classes n) - a| < ε)
    (hz : (Nat.card {C : Classes n // classValue n r C = 0} : ℝ)/Nat.card (Classes n) < ε) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses (Perm (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses (Perm (Fin n))) < ε := by
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := Hopkins.trace_realisation n0 hv
  have cl : ∀ (C : Classes n) (g : Perm (Fin n)), ConjClasses.mk g = C →
      LinearMap.trace ℂ V (ρ g) = (classValue n r C : ℂ) := by
    intro C g hg
    rw [tr,classValue,← hg,class_profile]
  refine ⟨V,ad,mo,fd,ρ,si,fun g => by rw [tr,Complex.intCast_im],?_,?_⟩
  · have eq : (fun C : Classes n => ∀ g, ConjClasses.mk g = C →
        (LinearMap.trace ℂ V (ρ g)).re < 0) = (fun C => classValue n r C < 0) := by
      funext C
      apply propext
      constructor
      · intro h
        have := h _ (mk_repr C)
        rw [cl C _ (mk_repr C),Complex.intCast_re] at this
        exact_mod_cast this
      · intro h g hg
        rw [cl C g hg,Complex.intCast_re]
        exact_mod_cast h
    rw [eq]
    exact hn
  · have eq : (fun C : Classes n => ∀ g, ConjClasses.mk g = C →
        LinearMap.trace ℂ V (ρ g) = 0) = (fun C => classValue n r C = 0) := by
      funext C
      apply propext
      constructor
      · intro h
        have := h _ (mk_repr C)
        rw [cl C _ (mk_repr C)] at this
        exact_mod_cast this
      · intro h g hg
        rw [cl C g hg]
        exact_mod_cast h
    rw [eq]
    exact hz

/-- The same for the restriction to the alternating group. The row must have few zeros
on the symmetric group, so that the restriction stays irreducible. -/
theorem alternating_of_row {n : ℕ} (n2 : 2 ≤ n) {r : List ℕ}
    (hv : OPAC038.Reduction.Valid n r) {a ε : ℝ}
    (few : (vanishing n r : ℝ)/Nat.card (Classes n) < 1/8)
    (odd : (Nat.card (Classes n):ℝ) ≤ 4 * Nat.card {C : Classes n // Parity.oddClass C})
    (hn : |(Nat.card {D : AltClasses n // classValue n r (full D) < 0} : ℝ)/
      Nat.card (AltClasses n) - a| < ε)
    (hz : (Nat.card {D : AltClasses n // classValue n r (full D) = 0} : ℝ)/
      Nat.card (AltClasses n) < ε) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (alternatingGroup (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (alternatingGroup (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses (alternatingGroup (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses (alternatingGroup (Fin n))) < ε := by
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := Hopkins.trace_realisation (by omega) hv
  have cl : ∀ (C : Classes n) (g : Perm (Fin n)), ConjClasses.mk g = C →
      LinearMap.trace ℂ V (ρ g) = (classValue n r C : ℂ) := by
    intro C g hg
    rw [tr,classValue,← hg,class_profile]
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk 1⟩
  have pos : (0:ℝ) < Nat.card (Classes n) := by exact_mod_cast Nat.card_pos
  have ex : ∃ C : Classes n, Parity.oddClass C ∧ classValue n r C ≠ 0 := by
    by_contra! k
    have le : (Nat.card {C : Classes n // Parity.oddClass C} : ℝ) ≤ vanishing n r := by
      exact_mod_cast Nat.card_le_card_of_injective
        (fun C : {C : Classes n // Parity.oddClass C} =>
          (⟨C.1,k C.1 C.2⟩ : {C : Classes n // classValue n r C = 0}))
        (fun C D h => Subtype.ext (Subtype.mk.inj h))
    rw [div_lt_iff₀ pos] at few
    linarith
  obtain ⟨C,oc,hC⟩ := ex
  have hs : sign (representative C) = -1 := by
    rcases Int.units_eq_one_or (sign (representative C)) with s|s
    · unfold Parity.oddClass at oc; rw [s] at oc; exact absurd oc (by decide)
    · exact s
  have ne : LinearMap.trace ℂ V (ρ (representative C)) ≠ 0 := by
    rw [cl C _ (mk_repr C)]
    exact_mod_cast hC
  have at' : ∀ (D : AltClasses n) (g : Alt n), ConjClasses.mk g = D →
      LinearMap.trace ℂ V (res (alternatingGroup (Fin n)) ρ g) =
        (classValue n r (full D) : ℂ) := by
    intro D g hg
    rw [res_apply]
    exact cl _ _ (by rw [← hg,full_mk])
  refine ⟨V,ad,mo,fd,res (alternatingGroup (Fin n)) ρ,res_simple (ε:=sign) si hs ne,
    fun g => by rw [at' _ g rfl,Complex.intCast_im],?_,?_⟩
  · have eq : (fun D : AltClasses n => ∀ g, ConjClasses.mk g = D →
        (LinearMap.trace ℂ V (res (alternatingGroup (Fin n)) ρ g)).re < 0) =
        fun D => classValue n r (full D) < 0 := by
      funext D
      apply propext
      constructor
      · intro h
        obtain ⟨g,hg⟩ := ConjClasses.mk_surjective D
        have := h g hg
        rw [at' D g hg,Complex.intCast_re] at this
        exact_mod_cast this
      · intro h g hg
        rw [at' D g hg,Complex.intCast_re]
        exact_mod_cast h
    rw [eq]
    exact hn
  · have eq : (fun D : AltClasses n => ∀ g, ConjClasses.mk g = D →
        LinearMap.trace ℂ V (res (alternatingGroup (Fin n)) ρ g) = 0) =
        fun D => classValue n r (full D) = 0 := by
      funext D
      apply propext
      constructor
      · intro h
        obtain ⟨g,hg⟩ := ConjClasses.mk_surjective D
        have := h g hg
        rw [at' D g hg] at this
        exact_mod_cast this
      · intro h g hg
        rw [at' D g hg]
        exact_mod_cast h
    rw [eq]
    exact hz

/-- Lower bounds for both signs determine the shares. -/
theorem shares_of_bounds {α : Type} [Finite α] [Nonempty α] (v : α → ℤ) {a δ ε : ℝ}
    (h1 : a - δ < (Nat.card {x // v x < 0} : ℝ)/Nat.card α)
    (h2 : 1 - a - δ < (Nat.card {x // 0 < v x} : ℝ)/Nat.card α) (hδ : 2*δ ≤ ε) :
    |(Nat.card {x // v x < 0} : ℝ)/Nat.card α - a| < ε ∧
      (Nat.card {x // v x = 0} : ℝ)/Nat.card α < ε := by
  letI := Fintype.ofFinite α
  have pos : (0:ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos
  have total : (Nat.card {x // v x < 0} : ℝ) + Nat.card {x // 0 < v x} +
      Nat.card {x // v x = 0} = Nat.card α := by
    have c1 := card_compl (fun x => v x < 0)
    have c2 := card_compl (fun x : {x // ¬ v x < 0} => 0 < v x.1)
    have e1 : Nat.card {x : {x // ¬ v x < 0} // 0 < v x.1} = Nat.card {x // 0 < v x} :=
      Nat.card_congr ⟨fun x => ⟨x.1.1,x.2⟩,fun x => ⟨⟨x.1,by have := x.2; omega⟩,x.2⟩,
        fun _ => rfl,fun _ => rfl⟩
    have e2 : Nat.card {x : {x // ¬ v x < 0} // ¬ 0 < v x.1} = Nat.card {x // v x = 0} :=
      Nat.card_congr ⟨fun x => ⟨x.1.1,by have := x.2; have := x.1.2; omega⟩,
        fun x => ⟨⟨x.1,by have := x.2; omega⟩,by have := x.2; dsimp only; omega⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [e1,e2] at c2
    have : Nat.card {x // v x < 0} + Nat.card {x // 0 < v x} + Nat.card {x // v x = 0} =
      Nat.card α := by omega
    exact_mod_cast this
  have q : (Nat.card {x // v x < 0} : ℝ)/Nat.card α + (Nat.card {x // 0 < v x} : ℝ)/Nat.card α +
      (Nat.card {x // v x = 0} : ℝ)/Nat.card α = 1 := by
    rw [← add_div,← add_div,total,div_self pos.ne']
  have z0 : 0 ≤ (Nat.card {x // v x = 0} : ℝ)/Nat.card α := by positivity
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,?_⟩ <;> linarith

/-- For every `a` with `0 < a < 1`, every `ε > 0` and every large `n` some irreducible
complex representation of the symmetric group has only real traces, a negative trace on a
share of the classes that differs from `a` by less than `ε`, and the trace zero on a share
less than `ε`. -/
theorem rows (a : ℝ) (h0 : 0 < a) (h1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses (Perm (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses (Perm (Fin n))) < ε := by
  by_cases ha : a < 1 - exp (-1)
  · exact edge a h0 ha ε hε
  have half : 1/2 < a := by
    have := exp_small
    linarith [not_lt.mp ha]
  obtain ⟨q,hq,L,hL,j,hj,l1,l2⟩ := level side_add_le half h1 (show 0 < ε/6 by positivity)
  obtain ⟨b1,b2⟩ := abs_lt.mp l1
  have s1 := side_share true hq hL hj (b := a - ε/2) (by linarith)
  have s2 := side_share false hq hL hj (b := 1 - a - ε/2) (by linarith)
  filter_upwards [s1,s2,Hopkins.paper_layout_fits q hq L hL j hj,eventually_gt_atTop 0]
    with n c1 c2 fit n0
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk 1⟩
  letI : Finite (Classes n) := Finite.of_surjective _ ConjClasses.mk_surjective
  rw [mass_classes,← total_eq] at c1 c2
  have sh := shares_of_bounds (fun C : Classes n => classValue n (Hopkins.actualRow q L j n) C)
    (a := a) (δ := ε/2) (ε := ε) (by simpa only [Signed,if_true] using c1)
    (by simpa only [Signed,Bool.false_eq_true,if_false] using c2) (by linarith)
  exact symmetric_of_row n0 (Hopkins.Layout.valid hL fit) sh.1 sh.2

/-- The same for the alternating groups. -/
theorem alternating_rows (a : ℝ) (h0 : 0 < a) (h1 : a < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (alternatingGroup (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (alternatingGroup (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses (alternatingGroup (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses (alternatingGroup (Fin n))) < ε := by
  by_cases ha : a < 1 - exp (-1)
  · exact alternating_edge a h0 ha ε hε
  have half : 1/2 < a := by
    have := exp_small
    linarith [not_lt.mp ha]
  let δ := min ε (1/8)
  have d0 : 0 < δ := lt_min hε (by norm_num)
  have dε : δ ≤ ε := min_le_left _ _
  have d8 : δ ≤ 1/8 := min_le_right _ _
  obtain ⟨q,hq,L,hL,j,hj,l1,l2⟩ := level side_add_le half h1 (show 0 < δ/12 by positivity)
  obtain ⟨b1,b2⟩ := abs_lt.mp l1
  have s1 := side_share true hq hL hj (b := a - δ/4) (by linarith)
  have s2 := side_share false hq hL hj (b := 1 - a - δ/4) (by linarith)
  have e1 := side_even true hq hL hj (b := a - δ/4) (by linarith)
  have e2 := side_even false hq hL hj (b := 1 - a - δ/4) (by linarith)
  have size := (Metric.tendsto_nhds.mp alt_all) (δ/16) (by positivity)
  filter_upwards [s1,s2,e1,e2,size,Hopkins.paper_layout_fits q hq L hL j hj,
    eventually_ge_atTop 2,many_odd] with n c1 c2 g1 g2 sz fit n2 odd
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk 1⟩
  haveI : Nonempty (AltClasses n) := ⟨ConjClasses.mk 1⟩
  letI : Finite (Classes n) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI : Finite (AltClasses n) := Finite.of_surjective _ ConjClasses.mk_surjective
  let r := Hopkins.actualRow q L j n
  rw [mass_classes,← total_eq] at c1 c2
  have sh := shares_of_bounds (fun C : Classes n => classValue n r C)
    (a := a) (δ := δ/4) (ε := δ) (by simpa only [Signed,if_true] using c1)
    (by simpa only [Signed,Bool.false_eq_true,if_false] using c2) (by linarith)
  have pp := positive_p n
  have ap : (0:ℝ) < Nat.card (AltClasses n) := by exact_mod_cast Nat.card_pos
  rw [Real.dist_eq] at sz
  have sz' : (Nat.card (AltClasses n):ℝ) < (1/2+δ/16) * Singletons.p n := by
    have := (abs_lt.mp sz).2
    rw [← div_lt_iff₀ pp]; linarith
  have low (Q : Classes n → Prop) (b : ℝ) (b0 : b ≤ 1)
      (h : b/2 < (evenShare Q : ℝ)/Singletons.p n) :
      b - δ/4 < (Nat.card {D : AltClasses n // Q (full D)} : ℝ)/Nat.card (AltClasses n) := by
    have m : (evenShare Q:ℝ) ≤ Nat.card {D : AltClasses n // Q (full D)} := by
      exact_mod_cast alt_low Q
    rw [lt_div_iff₀ ap]
    rw [lt_div_iff₀ pp] at h
    rcases le_total (b-δ/4) 0 with z | z
    · have x1 : (b-δ/4) * Nat.card (AltClasses n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg z ap.le
      rcases le_total b 0 with y | y
      · rcases eq_or_lt_of_le y with y | y
        · rw [y] at h; linarith
        · have x2 : (b-δ/4) * Nat.card (AltClasses n) < 0 :=
            mul_neg_of_neg_of_pos (by linarith) ap
          have x3 : (0:ℝ) ≤ evenShare Q := Nat.cast_nonneg _
          linarith
      · have : 0 ≤ b/2 * Singletons.p n := by positivity
        linarith
    · have x1 := mul_le_mul_of_nonneg_left sz'.le z
      have x2 : (b-δ/4) * ((1/2+δ/16) * Singletons.p n) ≤ b/2 * Singletons.p n := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ pp.le
        nlinarith
      linarith
  have even1 := low (fun C => classValue n r C < 0) (a-δ/4) (by linarith) (by
    have := evens_classes (n := n) (fun f => Character.value n r f < 0)
    change _ < (evenShare (fun C : Classes n => Character.value n r (profile (representative C)) < 0):ℝ)/_
    rw [this]; simpa only [Signed,if_true] using g1)
  have even2 := low (fun C => 0 < classValue n r C) (1-a-δ/4) (by linarith) (by
    have := evens_classes (n := n) (fun f => 0 < Character.value n r f)
    change _ < (evenShare (fun C : Classes n => 0 < Character.value n r (profile (representative C))):ℝ)/_
    rw [this]; simpa only [Signed,Bool.false_eq_true,if_false] using g2)
  have al := shares_of_bounds (fun D : AltClasses n => classValue n r (full D))
    (a := a) (δ := δ/2) (ε := ε) (by linarith) (by linarith) (by linarith)
  exact alternating_of_row n2 (Hopkins.Layout.valid hL fit) (sh.2.trans_le d8) odd al.1 al.2

end SignLaws
