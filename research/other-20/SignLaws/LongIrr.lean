import SignLaws.LongBeads
import SignLaws.Balance

/-!
# Bead sets and irreducible characters

The irreducible characters of the symmetric group on `n` letters correspond to the bead sets
of the partitions of `n`. On a cycle of length `k` with fixed points the value has the sign
of a sum over the beads.
-/
noncomputable section
open Finset Equiv
open scoped Classical Nat
namespace SignLaws

section Count
variable {G : Type} [Group G] [Fintype G]
open OPAC038 OPAC038.Schur

theorem mult_pos_same (U W : Space G)
    (hU : IsSimpleModule (MonoidAlgebra ℂ G) U.ρ.asModule)
    (hW : IsSimpleModule (MonoidAlgebra ℂ G) W.ρ.asModule) (h : 0 < U.mult W) : U.χ = W.χ := by
  obtain ⟨f,hf,nz⟩ := U.exists_hom W h
  have sU := subspaces_of_simple U.ρ hU
  have sW := subspaces_of_simple W.ρ hW
  have ker : LinearMap.ker f = ⊥ := by
    refine (sU.2 (LinearMap.ker f) fun g x hx => ?_).resolve_right fun t => ?_
    · rw [LinearMap.mem_ker] at hx ⊢; rw [hf g x,hx,map_zero]
    · exact nz (LinearMap.ker_eq_top.mp t)
  have ran : LinearMap.range f = ⊤ := by
    refine (sW.2 (LinearMap.range f) fun g x hx => ?_).resolve_left fun t => ?_
    · obtain ⟨y,rfl⟩ := hx; exact ⟨U.ρ g y,hf g y⟩
    · exact nz (LinearMap.range_eq_bot.mp t)
  let e : U.V ≃ₗ[ℂ] W.V := LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp ker,LinearMap.range_eq_top.mp ran⟩
  funext g
  have c : e.conj (U.ρ g) = W.ρ g := by
    ext x
    rw [LinearEquiv.conj_apply_apply]
    change f (U.ρ g (e.symm x)) = _
    rw [hf]
    exact congrArg _ (e.apply_symm_apply x)
  change LinearMap.trace ℂ _ _ = LinearMap.trace ℂ _ _
  rw [← c,LinearMap.trace_conj']

/-- A group has at most as many irreducible characters as conjugacy classes. -/
theorem irr_le : Finite {χ // χ ∈ Irr G} ∧
    Nat.card {χ // χ ∈ Irr G} ≤ Nat.card (ConjClasses G) := by
  have rep (χ : {χ // χ ∈ Irr G}) : ∃ U : Space G,
      IsSimpleModule (MonoidAlgebra ℂ G) U.ρ.asModule ∧ U.χ = χ.1 := by
    obtain ⟨V,ad,mo,fd,ρ,si,tr⟩ := χ.2
    exact ⟨@Space.mk G _ V ad mo fd ρ,si,funext fun g => (tr g).symm⟩
  choose U hU hχ using rep
  have cls (χ : {χ // χ ∈ Irr G}) (a b : G) (h : IsConj a b) : χ.1 a = χ.1 b := by
    obtain ⟨z,rfl⟩ := isConj_iff.mp h
    rw [← hχ]
    change LinearMap.trace ℂ _ _ = LinearMap.trace ℂ _ _
    rw [map_mul,LinearMap.trace_mul_comm,← map_mul,← mul_assoc,inv_mul_cancel,one_mul]
  let v : {χ // χ ∈ Irr G} → (ConjClasses G → ℂ) := fun χ =>
    Quotient.lift χ.1 (cls χ)
  have li : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s c h ψ hψ
    have e (g : G) : ∑ χ ∈ s, c χ * χ.1 g = 0 := by
      have := congrFun h (ConjClasses.mk g)
      rw [Finset.sum_apply] at this
      exact this
    have t : ∑ g : G, (U ψ).χ g⁻¹ * ∑ χ ∈ s, c χ * χ.1 g = 0 := by simp [e]
    simp_rw [mul_sum] at t
    rw [sum_comm] at t
    have q (χ : {χ // χ ∈ Irr G}) : ∑ g : G, (U ψ).χ g⁻¹ * (c χ * χ.1 g) =
        c χ * ((Fintype.card G : ℂ) * ((U ψ).mult (U χ) : ℂ)) := by
      rw [← (U ψ).sum_inner (U χ),mul_sum,hχ χ]
      exact sum_congr rfl fun g _ => by ring
    simp_rw [q] at t
    rw [sum_eq_single_of_mem ψ hψ] at t
    · have p := (U ψ).mult_pos (subspaces_of_simple _ (hU ψ)).1
      have cg : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have cm : ((U ψ).mult (U ψ) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
      exact (mul_eq_zero.mp t).resolve_right (mul_ne_zero cg cm)
    · intro χ _ ne
      have z : (U ψ).mult (U χ) = 0 := by
        by_contra k
        have := mult_pos_same _ _ (hU ψ) (hU χ) (Nat.pos_of_ne_zero k)
        rw [hχ,hχ] at this
        exact ne (Subtype.ext this.symm)
      rw [z]; simp
  haveI : Finite (ConjClasses G) := Finite.of_surjective _ ConjClasses.mk_surjective
  letI := Fintype.ofFinite (ConjClasses G)
  have fin : Finite {χ // χ ∈ Irr G} := li.finite
  refine ⟨fin,?_⟩
  letI := Fintype.ofFinite {χ // χ ∈ Irr G}
  have := li.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at this

end Count

namespace Long
open OPAC038 FrobeniusPoly Fermion SignCharacter

variable {r : ℕ}

/-- The beads in decreasing order. -/
def order (B : Finset ℕ) (h : B.card = r+1) (i : Fin (r+1)) : ℕ := B.orderEmbOfFin h i.rev

theorem order_anti (B : Finset ℕ) (h : B.card = r+1) : StrictAnti (order B h) :=
  fun _ _ hij => (B.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.mpr hij)

theorem order_image (B : Finset ℕ) (h : B.card = r+1) : univ.image (order B h) = B := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨i,-,rfl⟩; exact B.orderEmbOfFin_mem h _
  · intro hx
    rw [← mem_coe,← B.range_orderEmbOfFin h] at hx
    obtain ⟨i,rfl⟩ := hx
    exact ⟨i.rev,mem_univ _,by simp [order]⟩

theorem order_sum (B : Finset ℕ) (h : B.card = r+1) {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i, f (order B h i) = ∑ x ∈ B, f x := by
  conv_rhs => rw [← order_image B h]
  exact (sum_image fun _ _ _ _ e => (order_anti B h).injective e).symm

/-- The class function of an exponent vector. -/
def chi (n : ℕ) (x : E r) (f : ℕ → ℕ) : ℤ := (vandermonde r * cycleProduct r n f : Poly r) x

theorem chi_coeff {n : ℕ} (hn : 0 < n) (x : E r) (f : ℕ → ℕ) :
    (chi n x f : ℚ) = coeff n x f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [chi,cycles_eq]; rfl

theorem chi_signed {n : ℕ} (hn : 0 < n) (x : E r) :
    Virtual.Signed (fun g : Perm (Fin n) => chi n x (profile g)) :=
  Virtual.alt_signed (r:=r) (fun g : Perm (Fin n) => cycleProduct r n (profile g))
    (Virtual.power_action n hn) (Reflection.roots (r+1)) x

/-- The exponent vector of a bead set. -/
def vec (B : Finset ℕ) (h : B.card = r+1) : E r := fun i => (order B h i : ℤ)

theorem vec_level {n : ℕ} {B : Finset ℕ} (h : B ∈ beads (r+1) n) :
    level n (vec B (mem_beads.mp h).1) := by
  obtain ⟨c,s⟩ := mem_beads.mp h
  unfold level vec
  have a : (∑ i, (order B c i : ℤ)) = n + (stair (r+1) : ℤ) := by
    rw [order_sum B c (fun x => (x:ℤ)),← Nat.cast_sum,s]; push_cast; rfl
  have b : 2 * (stair (r+1) : ℤ) = ((r+1:ℕ):ℤ) * (((r+1:ℕ):ℤ)-1) := by
    have := Finset.sum_range_id_mul_two (r+1)
    unfold stair
    rw [Nat.add_sub_cancel] at this
    push_cast
    have : ((∑ i ∈ range (r+1), i : ℕ):ℤ) * 2 = (r+1)*r := by exact_mod_cast this
    push_cast at this
    linarith
  rw [a,mul_add,b]

theorem vec_nn (B : Finset ℕ) (h : B.card = r+1) : NN (vec B h) := fun _ => Nat.cast_nonneg _
theorem vec_injective (B : Finset ℕ) (h : B.card = r+1) : Function.Injective (vec B h) :=
  fun _ _ e => (order_anti B h).injective (Int.ofNat_injective e)

theorem K_other {B C : Finset ℕ} (hB : B.card = r+1) (hC : C.card = r+1) (h : B ≠ C) :
    K (vec B hB) (vec C hC) = 0 := by
  unfold K
  refine sum_eq_zero fun σ _ => ?_
  rw [hit,if_neg,mul_zero]
  rintro ⟨-,e⟩
  apply h
  rw [← order_image B hB,← order_image C hC]
  have e' : order B hB = order C hC ∘ σ := by
    funext i
    exact Int.ofNat_injective (congrFun e i)
  rw [e',← image_image,image_univ_equiv]

theorem differences_pos {e : Fin (r+1) → ℕ} (h : StrictAnti e) :
    0 < differences fun i => (e i : ℚ) := by
  unfold differences
  refine prod_pos fun i _ => prod_pos fun j hj => ?_
  have := h (Fin.rev_lt_rev.mpr (mem_Ioi.mp hj))
  have : (e i.rev : ℚ) < e j.rev := by exact_mod_cast this
  exact sub_pos.mpr this

/-- The positive factor in the values. -/
def factor (B : Finset ℕ) (h : B.card = r+1) (m : ℕ) : ℚ :=
  (m ! : ℚ) * (∏ i, ((order B h i) ! : ℚ)⁻¹) * differences fun i => (order B h i : ℚ)

theorem factor_pos (B : Finset ℕ) (h : B.card = r+1) (m : ℕ) : 0 < factor B h m := by
  unfold factor
  have := differences_pos (order_anti B h)
  have : 0 < ∏ i, ((order B h i) ! : ℚ)⁻¹ :=
    prod_pos fun i _ => inv_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
  have : (0:ℚ) < m ! := by exact_mod_cast m.factorial_pos
  positivity

/-- The profile of a cycle of length `k` with `m` fixed points. -/
def longProfile (k m : ℕ) : ℕ → ℕ := fun i => if i = 1 then m else if i = k then 1 else 0

theorem long_product {k m : ℕ} (hk : 2 ≤ k) :
    cycleProduct r (k+m) (longProfile k m) = powers r 1 ^ m * powers r k := by
  unfold cycleProduct
  rw [mul_comm,show longProfile k m 1 = m by simp [longProfile]]
  congr 1
  unfold cycles
  have h (a : ℕ) : ((List.range a).map fun i => powers r (i+2) ^ longProfile k m (i+2)).prod =
      if k < a+2 then powers r k else 1 := by
    induction a with
    | zero => rw [if_neg (by omega)]; rfl
    | succ a ih =>
      rw [List.range_succ,List.map_append,List.prod_append,ih,List.map_singleton,
        List.prod_singleton]
      by_cases e : a+2 = k
      · rw [if_neg (by omega),if_pos (by omega),e]
        simp [longProfile,show ¬ k = 1 by omega]
      · have : longProfile k m (a+2) = 0 := by simp [longProfile,e]
        rw [this,pow_zero,mul_one]
        by_cases q : k < a+2
        · rw [if_pos q,if_pos (by omega)]
        · rw [if_neg q,if_neg (by omega)]
  rw [h,if_pos (by omega)]

theorem one_product {n : ℕ} (hn : 0 < n) :
    cycleProduct r n (profile (1 : Perm (Fin n))) = powers r 1 ^ n :=
  Virtual.identity_cycleProduct _ n hn

/-- The signed weight of the bead `x` for the hooks of length `k`. -/
def hook (B : Finset ℕ) (k x : ℕ) : ℝ :=
  (x.descFactorial k : ℝ) * ∏ y ∈ B.erase x, ((x:ℝ) - k - y)/((x:ℝ) - y)

theorem hook_term (B : Finset ℕ) (h : B.card = r+1) (k : ℕ) (x : Fin (r+1)) :
    ((term (order B h) k x : ℚ) : ℝ) = hook B k (order B h x) := by
  have inj := (order_anti B h).injective
  have e : B.erase (order B h x) = (univ.erase x).image (order B h) := by
    rw [image_erase inj,order_image]
  unfold term hook
  rw [e,prod_image fun _ _ _ _ q => inj q]
  push_cast
  rfl

theorem chi_long {k m n : ℕ} (hk : 2 ≤ k) (hn : k+m = n) {B : Finset ℕ}
    (h : B ∈ beads (r+1) n) :
    (chi n (vec B (mem_beads.mp h).1) (longProfile k m) : ℝ) =
      (factor B (mem_beads.mp h).1 m : ℝ) * ∑ x ∈ B, hook B k x := by
  subst hn
  obtain ⟨c,s⟩ := mem_beads.mp h
  have total : ∑ i, order B c i = k + m + ∑ i : Fin (r+1), i.val := by
    rw [order_sum B c (fun x => x),s,stair,Fin.sum_univ_eq_sum_range (fun i => i)]
  have t := long_coefficient (r:=r) m k (order B c) (order_anti B c).injective total
  rw [chi,long_product hk,← mul_assoc]
  have t' := congrArg (Rat.cast (K:=ℝ)) t
  rw [Rat.cast_intCast,Rat.cast_mul,Rat.cast_sum] at t'
  simp_rw [hook_term] at t'
  rw [order_sum B c (hook B k)] at t'
  exact t'

theorem chi_one {n : ℕ} (hn : 0 < n) {B : Finset ℕ} (h : B ∈ beads (r+1) n) :
    0 ≤ chi n (vec B (mem_beads.mp h).1) (profile (1 : Perm (Fin n))) := by
  obtain ⟨c,s⟩ := mem_beads.mp h
  have total : ∑ i, order B c i = n + ∑ i : Fin (r+1), i.val := by
    rw [order_sum B c (fun x => x),s,stair,Fin.sum_univ_eq_sum_range (fun i => i)]
  have t := fillings (r:=r) n (order B c) total
  rw [chi,one_product hn]
  have : (0:ℚ) ≤ ((vandermonde r * powers r 1 ^ n : Poly r) (vec B c) : ℤ) := by
    unfold vec; rw [t]; exact (factor_pos B c n).le
  exact_mod_cast this

theorem chi_irr {n : ℕ} (hn : 0 < n) {B : Finset ℕ} (h : B ∈ beads (r+1) n) :
    (fun g : Perm (Fin n) => (chi n (vec B (mem_beads.mp h).1) (profile g) : ℂ)) ∈
      Irr (Perm (Fin n)) := by
  have unit : (∑ g : Perm (Fin n), chi n (vec B (mem_beads.mp h).1) (profile g) ^ 2) =
      (Fintype.card (Perm (Fin n)) : ℤ) := by
    apply norm_of_avg n (fun f => chi n (vec B (mem_beads.mp h).1) f)
    have e := gram_exact n _ _ (vec_level h) (vec_level h)
    rw [K_self _ (vec_nn B _) (vec_injective B _),Int.cast_one] at e
    simp_rw [chi_coeff hn]
    exact e
  obtain ⟨V,ad,mo,fd,ρ,nt,si,tr⟩ := Schur.irreducible _ (chi_signed hn _) unit (chi_one hn h)
  exact ⟨V,ad,mo,fd,ρ,Schur.simple_of_subspaces ρ nt si,fun g => (tr g).symm⟩

theorem chi_distinct {n : ℕ} (hn : 0 < n) {B C : Finset ℕ} (hB : B ∈ beads (r+1) n)
    (hC : C ∈ beads (r+1) n)
    (e : ∀ g : Perm (Fin n), chi n (vec B (mem_beads.mp hB).1) (profile g) =
      chi n (vec C (mem_beads.mp hC).1) (profile g)) : B = C := by
  by_contra ne
  have a := gram_exact n _ _ (vec_level hB) (vec_level hB)
  have b := gram_exact n _ _ (vec_level hB) (vec_level hC)
  rw [K_self _ (vec_nn B _) (vec_injective B _)] at a
  rw [K_other _ _ ne] at b
  have q : gram n (vec B (mem_beads.mp hB).1) (vec B (mem_beads.mp hB).1) =
      gram n (vec B (mem_beads.mp hB).1) (vec C (mem_beads.mp hC).1) := by
    unfold gram CycleWeights.avg
    refine sum_congr rfl fun f hf => ?_
    obtain ⟨g,rfl⟩ := realised (CycleWeights.mem.mp hf)
    beta_reduce
    rw [← chi_coeff hn,← chi_coeff hn,e g]
  rw [a,b] at q
  norm_num at q

/-- The bead sets correspond to the irreducible characters. -/
theorem irr_beads {n : ℕ} (hn : 0 < n) :
    ∃ Φ : {B // B ∈ beads n n} ≃ {χ // χ ∈ Irr (Perm (Fin n))},
      ∀ (B : {B // B ∈ beads n n}) (k m : ℕ) (g : Perm (Fin n)), 2 ≤ k → k+m = n →
        profile g = longProfile k m →
        ∃ c : ℝ, 0 < c ∧ (Φ B).1 g = ((c * ∑ x ∈ B.1, hook B.1 k x : ℝ) : ℂ) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  let f : {B // B ∈ beads (r+1) (r+1)} → {χ // χ ∈ Irr (Perm (Fin (r+1)))} :=
    fun B => ⟨_,chi_irr hn B.2⟩
  have inj : Function.Injective f := by
    intro B C e
    apply Subtype.ext
    apply chi_distinct hn B.2 C.2
    intro g
    have := congrFun (congrArg Subtype.val e) g
    exact Int.cast_injective this
  obtain ⟨fin,le⟩ := irr_le (G:=Perm (Fin (r+1)))
  have same : Nat.card {B // B ∈ beads (r+1) (r+1)} = Nat.card (ConjClasses (Perm (Fin (r+1)))) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,beads_count le_rfl]
    exact (OPAC038.Limit.total_eq (r+1)).symm
  have bij : Function.Bijective f := by
    letI := Fintype.ofFinite {χ // χ ∈ Irr (Perm (Fin (r+1)))}
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,?_⟩
    have g := Nat.card_le_card_of_injective f inj
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    omega
  refine ⟨Equiv.ofBijective f bij,fun B k m g hk hkm hg => ?_⟩
  refine ⟨factor B.1 (mem_beads.mp B.2).1 m,by exact_mod_cast factor_pos _ _ _,?_⟩
  rw [← chi_long hk hkm B.2,← hg]
  change ((_ : ℤ) : ℂ) = _
  rw [Complex.ofReal_intCast]

end Long
end SignLaws
