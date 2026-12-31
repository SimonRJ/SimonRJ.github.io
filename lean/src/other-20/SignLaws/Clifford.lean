import SignLaws.Balance
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Restriction to the kernel of a sign

Let `ε : G → {1,-1}` be a homomorphism and `ρ` an irreducible complex
representation of `G`. Either the restriction of `ρ` to the kernel of `ε` is
irreducible, or the space is the direct sum of an irreducible subspace `W` of
the kernel and of its translate. In the second case all traces outside the
kernel vanish.
-/
noncomputable section
namespace SignLaws

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

def res (H : Subgroup G) (ρ : Representation ℂ G V) : Representation ℂ H V :=
  ρ.comp H.subtype

theorem res_apply (H : Subgroup G) (ρ : Representation ℂ G V) (h : H) :
    res H ρ h = ρ (h : G) := rfl

variable (ε : G →* ℤˣ) (ρ : Representation ℂ G V)

/-- A subspace that the kernel of `ε` maps to itself. -/
def Stable (W : Submodule ℂ V) : Prop := ∀ g, ε g = 1 → ∀ x ∈ W, ρ g x ∈ W

variable {ε ρ} {W : Submodule ℂ V} {τ : G}

theorem apply_mul (g h : G) (x : V) : ρ (g*h) x = ρ g (ρ h x) := by
  rw [map_mul]; rfl

theorem to_translate (hW : Stable ε ρ W) (hτ : ε τ = -1) {g : G} (hg : ε g = -1) {x : V}
    (hx : x ∈ W) : ρ g x ∈ W.map (ρ τ) := by
  refine Submodule.mem_map.mpr ⟨ρ (τ⁻¹*g) x,hW _ (by simp [hτ,hg]) x hx,?_⟩
  rw [← apply_mul,mul_inv_cancel_left]

theorem from_translate (hW : Stable ε ρ W) (hτ : ε τ = -1) {g : G} (hg : ε g = -1) {x : V}
    (hx : x ∈ W.map (ρ τ)) : ρ g x ∈ W := by
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
  rw [← apply_mul]
  exact hW _ (by simp [hτ,hg]) y hy

theorem translate_stable (hW : Stable ε ρ W) (hτ : ε τ = -1) :
    Stable ε ρ (W.map (ρ τ)) := by
  intro g hg x hx
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
  rw [← apply_mul]
  exact to_translate hW hτ (by simp [hτ,hg]) hy

/-- A proper stable subspace is a complement of its translate. -/
theorem isCompl_translate (si : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule)
    (hW : Stable ε ρ W) (hτ : ε τ = -1) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) :
    IsCompl W (W.map (ρ τ)) := by
  have key := (subspaces_of_simple ρ si).2
  have both : ∀ g x, (x ∈ W → ρ g x ∈ W ∨ ρ g x ∈ W.map (ρ τ)) := by
    intro g x hx
    rcases Int.units_eq_one_or (ε g) with h|h
    · exact .inl (hW g h x hx)
    · exact .inr (to_translate hW hτ h hx)
  have inter := key (W ⊓ W.map (ρ τ)) (by
    intro g x hx
    obtain ⟨a,b⟩ := Submodule.mem_inf.mp hx
    rcases Int.units_eq_one_or (ε g) with h|h
    · exact Submodule.mem_inf.mpr ⟨hW g h x a,translate_stable hW hτ g h x b⟩
    · exact Submodule.mem_inf.mpr ⟨from_translate hW hτ h b,to_translate hW hτ h a⟩)
  have sum := key (W ⊔ W.map (ρ τ)) (by
    intro g x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    rcases Int.units_eq_one_or (ε g) with h|h
    · exact Submodule.add_mem_sup (hW g h a ha) (translate_stable hW hτ g h b hb)
    · rw [add_comm]
      exact Submodule.add_mem_sup (from_translate hW hτ h hb) (to_translate hW hτ h ha))
  constructor
  · rw [disjoint_iff]
    exact inter.resolve_right fun h => h1 (top_unique (h ▸ inf_le_left))
  · rw [codisjoint_iff]
    exact sum.resolve_left fun h => h0 (bot_unique (h ▸ le_sup_left))

theorem internal (h : IsCompl W (W.map (ρ τ))) :
    DirectSum.IsInternal (fun i : Bool => cond i W (W.map (ρ τ))) := by
  apply (DirectSum.isInternal_submodule_iff_isCompl _ (i:=true) (j:=false) (by decide)
    (by ext i; cases i <;> simp)).mpr
  exact h

variable [Module.Finite ℂ V]

/-- If the restriction to the kernel is reducible, the traces outside of the
kernel vanish. -/
theorem trace_outside (si : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule)
    (hW : Stable ε ρ W) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) {g : G} (hg : ε g = -1) :
    LinearMap.trace ℂ V (ρ g) = 0 := by
  have h := isCompl_translate si hW hg h0 h1
  refine LinearMap.trace_eq_zero_of_mapsTo_ne (internal h) not (by decide) ?_
  intro i
  cases i
  · intro x hx; exact from_translate hW hg hg hx
  · intro x hx; exact to_translate hW hg hg hx

/-- An irreducible representation with a nonzero trace outside of the kernel
stays irreducible on the kernel. -/
theorem res_simple (si : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule)
    {g : G} (hg : ε g = -1) (ht : LinearMap.trace ℂ V (ρ g) ≠ 0) :
    IsSimpleModule (MonoidAlgebra ℂ ε.ker) (res ε.ker ρ).asModule := by
  refine OPAC038.Schur.simple_of_subspaces _ (subspaces_of_simple ρ si).1 fun U hU => ?_
  by_contra! h
  exact ht (trace_outside (W:=U) si
    (fun k hk x hx => hU ⟨k,MonoidHom.mem_ker.mpr hk⟩ x hx) h.1 h.2 hg)

/-- The representation of the kernel on a stable subspace. -/
def sub (hW : Stable ε ρ W) : Representation ℂ ε.ker W where
  toFun h := (ρ (h : G)).restrict (hW h (MonoidHom.mem_ker.mp h.2))
  map_one' := by ext x; simp
  map_mul' g h := by
    ext x
    simp

omit [Module.Finite ℂ V] in
theorem sub_coe (hW : Stable ε ρ W) (h : ε.ker) (x : W) :
    ((sub hW h x : W) : V) = ρ (h : G) x := rfl

theorem finrank_twice (si : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule)
    (hW : Stable ε ρ W) (hτ : ε τ = -1) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) :
    2 * Module.finrank ℂ W = Module.finrank ℂ V := by
  have inj : Function.Injective (ρ τ) := by
    intro x y h
    have := congrArg (ρ τ⁻¹) h
    rwa [← apply_mul,← apply_mul,inv_mul_cancel,map_one] at this
  have h := Submodule.finrank_add_eq_of_isCompl (isCompl_translate si hW hτ h0 h1)
  have k := (Submodule.equivMapOfInjective (ρ τ) inj W).finrank_eq
  omega

theorem sub_simple (si : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule)
    (hW : Stable ε ρ W) (hτ : ε τ = -1) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) :
    IsSimpleModule (MonoidAlgebra ℂ ε.ker) (sub hW).asModule := by
  refine OPAC038.Schur.simple_of_subspaces _ (Submodule.nontrivial_iff_ne_bot.mpr h0)
    fun U hU => ?_
  by_cases hb : U = ⊥
  · exact .inl hb
  right
  let U' := U.map W.subtype
  have le : U' ≤ W := Submodule.map_subtype_le _ _
  have st : Stable ε ρ U' := by
    intro g hg x hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    exact Submodule.mem_map.mpr ⟨_,hU ⟨g,MonoidHom.mem_ker.mpr hg⟩ y hy,rfl⟩
  have b0 : U' ≠ ⊥ := by
    intro h
    exact hb (Submodule.map_injective_of_injective W.injective_subtype
      (h.trans (Submodule.map_bot _).symm))
  have b1 : U' ≠ ⊤ := fun h => h1 (top_unique (h ▸ le))
  have e := (finrank_twice si st hτ b0 b1).trans (finrank_twice si hW hτ h0 h1).symm
  have eq : U' = W := Submodule.eq_of_le_of_finrank_eq le (by omega)
  apply top_unique
  intro x _
  have hx : (x:V) ∈ U' := by rw [eq]; exact x.2
  obtain ⟨y,hy,hyx⟩ := Submodule.mem_map.mp hx
  have yx : y = x := Subtype.ext hyx
  exact yx ▸ hy

/-- The trace of `ρ` on the kernel is the sum of the trace on `W` and of the
trace on `W` at the conjugate element. -/
theorem trace_inside (si : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule)
    (hW : Stable ε ρ W) (hτ : ε τ = -1) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) (g k : ε.ker)
    (hk : (k:G) = τ⁻¹ * g * τ) :
    LinearMap.trace ℂ V (ρ (g:G)) =
      LinearMap.trace ℂ W (sub hW g) + LinearMap.trace ℂ W (sub hW k) := by
  have hg : ε (g:G) = 1 := MonoidHom.mem_ker.mp g.2
  have maps : ∀ i : Bool, Set.MapsTo (ρ (g:G)) (cond i W (W.map (ρ τ)) : Submodule ℂ V)
      (cond i W (W.map (ρ τ)) : Submodule ℂ V) := by
    intro i
    cases i
    · intro x hx; exact translate_stable hW hτ g hg x hx
    · intro x hx; exact hW g hg x hx
  rw [LinearMap.trace_eq_sum_trace_restrict
    (internal (isCompl_translate si hW hτ h0 h1)) maps,Fintype.sum_bool]
  congr 1
  have inj : Function.Injective (ρ τ) := by
    intro x y h
    have := congrArg (ρ τ⁻¹) h
    rwa [← apply_mul,← apply_mul,inv_mul_cancel,map_one] at this
  let e : W ≃ₗ[ℂ] W.map (ρ τ) := Submodule.equivMapOfInjective (ρ τ) inj W
  rw [← LinearMap.trace_conj' (sub hW k) e]
  congr 1
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  have h1 : ((e y : W.map (ρ τ)) : V) = ρ τ y := rfl
  have h2 : e.conj (sub hW k) (e y) = e (sub hW k y) := by
    show e (sub hW k (e.symm (e y))) = _
    rw [e.symm_apply_apply]
  refine Eq.trans ?_ (congrArg (fun z : W.map (ρ τ) => (z:V)) h2.symm)
  show ρ (g:G) (e y : W.map (ρ τ)) = ρ τ (sub hW k y : W)
  rw [h1,sub_coe,hk,← apply_mul,← apply_mul]
  congr 2
  group

end SignLaws
