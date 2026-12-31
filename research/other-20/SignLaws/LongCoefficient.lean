import VirtualDet
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Characters on one cycle and fixed points

The coefficient of the alternating product times a power of the first power sum is the
number of standard fillings, given by the differences of the exponents. With one more
power sum this gives the values of a character on the permutations with one long cycle
as a sum over the exponents.
-/
noncomputable section
open Finset Equiv
namespace SignLaws.Long
open OPAC038 FrobeniusPoly
open scoped Nat

variable {r : ℕ}

/-- Add an integer to one coordinate. -/
def bump (e : E r) (i : Fin (r+1)) (k : ℤ) : E r := Function.update e i (e i + k)

theorem bump_eq (e : E r) (i : Fin (r+1)) (k : ℤ) : e - k • basis r i.val = bump e i (-k) := by
  funext j
  unfold bump basis
  by_cases h : j = i
  · subst h; simp; ring
  · rw [Function.update_of_ne h]
    simp [show ¬ i.val = j.val from fun e => h (Fin.ext e.symm)]

theorem powers_coeff (P : Poly r) (k : ℕ) (e : E r) :
    (P * powers r k) e = ∑ i : Fin (r+1), P (bump e i (-(k:ℤ))) := by
  have h (xs : List ℕ) : (P * (xs.map (fun i => X r i ^ k)).sum) e =
      (xs.map (fun i => P (e - (k:ℤ) • basis r i))).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,mul_add,add_coeff,power_coeff,ih,List.map_cons,
        List.sum_cons]
  rw [powers,h]
  simp_rw [← bump_eq]
  rw [Fin.sum_univ_eq_sum_range (fun i => P (e - (k:ℤ) • basis r i)) (r+1)]
  have g (f : ℕ → ℤ) (m : ℕ) : ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
   induction m with
   | zero => rfl
   | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ,List.map_singleton,
      List.sum_singleton]
  exact g _ _

/-- The multinomial coefficient of a power of a sum, zero outside its support. -/
def multi (m : ℕ) (a : E r) : ℚ :=
  if (∀ i, 0 ≤ a i) ∧ ∑ i, a i = m then (m ! : ℚ) * ∏ i, ((a i).toNat ! : ℚ)⁻¹ else 0

theorem multi_coeff (m : ℕ) (a : E r) : (((powers r 1 ^ m : Poly r) a : ℤ) : ℚ) = multi m a := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero,AddMonoidAlgebra.one_def,AddMonoidAlgebra.single_apply]
    unfold multi
    by_cases h : a = 0
    · subst h; simp
    · rw [if_neg (Ne.symm h),if_neg]
      · rfl
      · rintro ⟨p,s⟩
        apply h
        funext i
        exact (sum_eq_zero_iff_of_nonneg fun i _ => p i).mp (by simpa using s) i (mem_univ i)
  | succ m ih =>
    rw [pow_succ,powers_coeff]
    push_cast
    simp_rw [ih]
    have total (i : Fin (r+1)) : ∑ j, bump a i (-1) j = ∑ j, a j - 1 := by
      unfold bump
      rw [sum_update_of_mem (mem_univ i),← add_sum_erase _ _ (mem_univ i),sdiff_singleton_eq_erase]
      ring
    by_cases h : (∀ i, 0 ≤ a i) ∧ ∑ i, a i = (m+1:ℕ)
    · have t (i : Fin (r+1)) : multi m (bump a i (-1)) =
          (m ! : ℚ) * (∏ j, ((a j).toNat ! : ℚ)⁻¹) * (a i : ℤ) := by
        unfold multi
        by_cases z : a i = 0
        · rw [if_neg,z]
          · simp
          · rintro ⟨p,-⟩
            have := p i
            simp [bump,z] at this
        · have pi : 1 ≤ a i := by have := h.1 i; omega
          rw [if_pos,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => ((a j).toNat ! : ℚ)⁻¹) (mem_univ i)]
          · have rest : ∏ j ∈ univ.erase i, (((bump a i (-1)) j).toNat ! : ℚ)⁻¹ =
                ∏ j ∈ univ.erase i, ((a j).toNat ! : ℚ)⁻¹ :=
              prod_congr rfl fun j hj => by rw [bump,Function.update_of_ne (ne_of_mem_erase hj)]
            rw [rest,bump,Function.update_self]
            obtain ⟨q,hq⟩ : ∃ q : ℕ, a i = q+1 := ⟨(a i - 1).toNat,by omega⟩
            rw [hq,show ((q:ℤ)+1+-1).toNat = q by omega,show ((q:ℤ)+1).toNat = q+1 by omega,
              Nat.factorial_succ]
            have : (q ! : ℚ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
            push_cast
            field_simp
            ring
          · refine ⟨fun j => ?_,by rw [total,h.2]; push_cast; ring⟩
            unfold bump
            by_cases e : j = i
            · subst e; rw [Function.update_self]; omega
            · rw [Function.update_of_ne e]; exact h.1 j
      simp_rw [t]
      rw [← mul_sum,← Int.cast_sum,h.2,multi,if_pos h,Nat.factorial_succ]
      push_cast
      ring
    · rw [multi,if_neg h]
      refine sum_eq_zero fun i _ => ?_
      rw [multi,if_neg]
      rintro ⟨p,s⟩
      apply h
      refine ⟨fun j => ?_,by rw [total] at s; push_cast; omega⟩
      have := p j
      unfold bump at this
      by_cases e : j = i
      · subst e; rw [Function.update_self] at this; omega
      · rwa [Function.update_of_ne e] at this

/-- The product of the differences of the exponents, in increasing order. -/
def differences (e : Fin (r+1) → ℚ) : ℚ :=
  ∏ i : Fin (r+1), ∏ j ∈ Ioi i, (e j.rev - e i.rev)

theorem falling_det (e : Fin (r+1) → ℕ) :
    ∑ σ : Perm (Fin (r+1)), ((Perm.sign σ : ℤ) : ℚ) *
      ∏ i, ((e i).descFactorial (r-(σ i).val) : ℚ) = differences fun i => (e i : ℚ) := by
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin (r+1) => (e i.rev : ℚ)) (fun j => descPochhammer ℚ j.val)
    (fun j => descPochhammer_natDegree _ _) (fun j => monic_descPochhammer _ _)
  rw [Matrix.det_vandermonde] at h
  unfold differences
  rw [h,← Matrix.det_submatrix_equiv_self Fin.revPerm,← Matrix.det_transpose,Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [Matrix.transpose_apply,Matrix.submatrix_apply,Matrix.of_apply,Fin.revPerm_apply,
    Fin.rev_rev]
  rw [descPochhammer_eval_eq_descFactorial]
  congr 2
  rw [Fin.val_rev]; omega

theorem alternating_expand (m : ℕ) (e : E r) :
    (((vandermonde r * powers r 1 ^ m : Poly r) e : ℤ) : ℚ) =
      ∑ σ : Perm (Fin (r+1)), ((Perm.sign σ : ℤ) : ℚ) *
        multi m (e - fun i => ((r-(σ i).val:ℕ):ℤ)) := by
  classical
  rw [← Fermion.vacuum_det,Matrix.det_apply,sum_mul,Virtual.coeff_sum]
  push_cast
  refine sum_congr rfl fun σ _ => ?_
  rw [smul_mul_assoc,Fermion.signed_coeff]
  simp_rw [Fermion.vacuumMatrix_apply]
  rw [Fermion.monomial_product,mul_comm (mono _),mono_coeff]
  push_cast
  rw [multi_coeff]

theorem fillings_neg (m : ℕ) (e : E r) {i : Fin (r+1)} (h : e i < 0) :
    (vandermonde r * powers r 1 ^ m : Poly r) e = 0 := by
  have : (((vandermonde r * powers r 1 ^ m : Poly r) e : ℤ) : ℚ) = 0 := by
    rw [alternating_expand]
    refine sum_eq_zero fun σ _ => ?_
    rw [multi,if_neg,mul_zero]
    rintro ⟨p,-⟩
    have := p i
    simp only [Pi.sub_apply] at this
    omega
  exact_mod_cast this

/-- The formula for the coefficient on fixed points. -/
theorem fillings (m : ℕ) (e : Fin (r+1) → ℕ) (h : ∑ i, e i = m + ∑ i : Fin (r+1), i.val) :
    (((vandermonde r * powers r 1 ^ m : Poly r) (fun i => (e i:ℤ)) : ℤ) : ℚ) =
      (m ! : ℚ) * (∏ i, ((e i) ! : ℚ)⁻¹) * differences fun i => (e i : ℚ) := by
  rw [alternating_expand,← falling_det,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]
  congr 1
  rw [mul_assoc,← prod_mul_distrib]
  have total : ∑ i, ((e i:ℤ) - ((r-(σ i).val:ℕ):ℤ)) = m := by
    rw [sum_sub_distrib,Equiv.sum_comp σ (fun i : Fin (r+1) => ((r-i.val:ℕ):ℤ)),
      ← Equiv.sum_comp Fin.revPerm (fun i : Fin (r+1) => ((r-i.val:ℕ):ℤ))]
    have : ∀ i : Fin (r+1), ((r-(Fin.revPerm i).val:ℕ):ℤ) = (i.val:ℤ) := by
      intro i; rw [Fin.revPerm_apply,Fin.val_rev]; omega
    simp_rw [this]
    have q : (∑ i, (e i:ℤ)) = m + ∑ i : Fin (r+1), (i.val:ℤ) := by exact_mod_cast h
    rw [q]; ring
  unfold multi
  by_cases p : ∀ i, r-(σ i).val ≤ e i
  · rw [if_pos ⟨fun i => by have := p i; simp only [Pi.sub_apply]; omega,total⟩]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have q := p i
    simp only [Pi.sub_apply]
    rw [show ((e i:ℤ) - ((r-(σ i).val:ℕ):ℤ)).toNat = e i - (r-(σ i).val) by omega]
    have := Nat.factorial_mul_descFactorial q
    have a : ((e i) ! : ℚ) ≠ 0 := by exact_mod_cast (e i).factorial_ne_zero
    have b : ((e i - (r-(σ i).val)) ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have c : ((e i - (r-(σ i).val)) ! : ℚ) * ((e i).descFactorial (r-(σ i).val) : ℚ) = (e i) ! := by
      exact_mod_cast this
    rw [← c]
    have d : ((e i).descFactorial (r-(σ i).val) : ℚ) ≠ 0 := by
      intro z; rw [z,mul_zero] at c; exact a c.symm
    field_simp
  · rw [if_neg (fun q => p fun i => by have := q.1 i; simp only [Pi.sub_apply] at this; omega)]
    push_neg at p
    obtain ⟨i,hi⟩ := p
    rw [prod_eq_zero (mem_univ i),mul_zero]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]
    simp

/-! ## One long cycle -/

/-- Changing one exponent changes the product of the differences by a quotient. -/
theorem differences_update (v : Fin (r+1) → ℚ) (x : Fin (r+1)) (t : ℚ)
    (h : ∀ y, y ≠ x → v x ≠ v y) :
    differences (Function.update v x t) =
      differences v * ∏ y ∈ univ.erase x, (t - v y)/(v x - v y) := by
  classical
  unfold differences
  rw [prod_sigma',prod_sigma']
  let S : Finset ((_ : Fin (r+1)) × Fin (r+1)) := univ.sigma fun i => Ioi i
  let Q : ((_ : Fin (r+1)) × Fin (r+1)) → Prop := fun p => p.1.rev = x ∨ p.2.rev = x
  have pick (w : Fin (r+1) → ℚ) (hw : ∀ y, y ≠ x → w y = v y) :
      ∏ p ∈ S with Q p, (w p.2.rev - w p.1.rev) =
        ∏ y ∈ univ.erase x, (if x < y then w x - v y else v y - w x) := by
    refine prod_bij' (fun p _ => if p.1.rev = x then p.2.rev else p.1.rev)
      (fun y _ => if x < y then ⟨y.rev,x.rev⟩ else ⟨x.rev,y.rev⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      have a := mem_Ioi.mp (mem_sigma.mp a).2
      dsimp only at a ⊢
      rw [mem_erase]
      refine ⟨?_,mem_univ _⟩
      split_ifs with c
      · intro d; rw [← c] at d; exact a.ne' (Fin.rev_injective d)
      · exact c
    · intro y hy
      have ne := ne_of_mem_erase hy
      dsimp only
      split_ifs with c
      · refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _,mem_Ioi.mpr (Fin.rev_lt_rev.mpr c)⟩,.inr ?_⟩
        exact Fin.rev_rev x
      · refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _,mem_Ioi.mpr (Fin.rev_lt_rev.mpr ?_)⟩,.inl ?_⟩
        · exact lt_of_le_of_ne (not_lt.mp c) ne
        · exact Fin.rev_rev x
    · rintro ⟨i,j⟩ hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      have a := mem_Ioi.mp (mem_sigma.mp a).2
      dsimp only [Q] at a b ⊢
      by_cases c : i.rev = x
      · rw [if_pos c,if_neg,Fin.rev_rev,← c,Fin.rev_rev]
        rw [← c]; exact not_lt.mpr (Fin.rev_lt_rev.mpr a).le
      · have d := b.resolve_left c
        rw [if_neg c,if_pos,Fin.rev_rev,← d,Fin.rev_rev]
        rw [← d]; exact Fin.rev_lt_rev.mpr a
    · intro y hy
      have ne := ne_of_mem_erase hy
      dsimp only
      split_ifs with c d d
      · exact absurd (by simpa using d) ne
      · simp
      · simp
      · simp at d
    · rintro ⟨i,j⟩ hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      have a := mem_Ioi.mp (mem_sigma.mp a).2
      dsimp only [Q] at a b ⊢
      have a' := Fin.rev_lt_rev.mpr a
      by_cases c : i.rev = x
      · have n : j.rev ≠ x := fun d => a.ne' (Fin.rev_injective (d.trans c.symm))
        rw [if_pos c,if_neg,hw _ n,c]
        rw [← c]; exact not_lt.mpr a'.le
      · have d := b.resolve_left c
        rw [if_neg c,if_pos,hw _ c,d]
        rw [← d]; exact a'
  have rest : ∏ p ∈ S with ¬ Q p, (Function.update v x t p.2.rev - Function.update v x t p.1.rev) =
      ∏ p ∈ S with ¬ Q p, (v p.2.rev - v p.1.rev) := by
    refine prod_congr rfl fun p hp => ?_
    have := (mem_filter.mp hp).2
    simp only [Q,not_or] at this
    rw [Function.update_of_ne this.1,Function.update_of_ne this.2]
  rw [← prod_filter_mul_prod_filter_not S Q,← prod_filter_mul_prod_filter_not S Q (fun p => v p.2.rev - v p.1.rev),
    rest,pick _ (fun y hy => Function.update_of_ne hy _ _),pick v (fun _ _ => rfl),Function.update_self,
    mul_right_comm,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun y hy => ?_
  have := sub_ne_zero.mpr (h y (ne_of_mem_erase hy))
  split_ifs
  · field_simp
  · rw [← neg_sub (v x) (v y),← neg_sub t (v y)]; field_simp; ring

/-- The term of the exponent `x` in the sum over the hooks of length `k`. -/
def term (e : Fin (r+1) → ℕ) (k : ℕ) (x : Fin (r+1)) : ℚ :=
  ((e x).descFactorial k : ℚ) * ∏ y ∈ univ.erase x, ((e x:ℚ) - k - e y)/((e x:ℚ) - e y)

/-- The coefficient for one cycle of length `k` and `m` fixed points. -/
theorem long_coefficient (m k : ℕ) (e : Fin (r+1) → ℕ) (inj : Function.Injective e)
    (h : ∑ i, e i = k + m + ∑ i : Fin (r+1), i.val) :
    (((vandermonde r * powers r 1 ^ m * powers r k : Poly r) (fun i => (e i:ℤ)) : ℤ) : ℚ) =
      ((m ! : ℚ) * (∏ i, ((e i) ! : ℚ)⁻¹) * differences fun i => (e i : ℚ)) *
        ∑ x, term e k x := by
  rw [powers_coeff,mul_sum]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  by_cases c : k ≤ e x
  · have b : bump (r:=r) (fun i => (e i:ℤ)) x (-(k:ℤ)) =
        fun i => ((Function.update e x (e x - k) i : ℕ) : ℤ) := by
      funext i
      unfold bump
      by_cases d : i = x
      · subst d; rw [Function.update_self,Function.update_self]; dsimp only; omega
      · rw [Function.update_of_ne d,Function.update_of_ne d]
    have s : ∑ i, Function.update e x (e x - k) i = m + ∑ i : Fin (r+1), i.val := by
      rw [sum_update_of_mem (mem_univ x),sdiff_singleton_eq_erase]
      rw [← add_sum_erase _ _ (mem_univ x)] at h
      omega
    have u : (fun i => ((Function.update e x (e x - k) i : ℕ) : ℚ)) =
        Function.update (fun i => (e i:ℚ)) x ((e x:ℚ) - k) := by
      funext i
      by_cases d : i = x
      · subst d; rw [Function.update_self,Function.update_self]; push_cast [c]; ring
      · rw [Function.update_of_ne d,Function.update_of_ne d]
    rw [b,fillings m _ s,u,differences_update _ _ _
      (fun y hy d => hy (inj (by exact_mod_cast d.symm)))]
    have f : ∏ i, ((Function.update e x (e x - k) i) ! : ℚ)⁻¹ =
        (∏ i, ((e i) ! : ℚ)⁻¹) * ((e x).descFactorial k : ℚ) := by
      rw [← mul_prod_erase _ _ (mem_univ x),← mul_prod_erase univ (fun i => ((e i) ! : ℚ)⁻¹) (mem_univ x),
        Function.update_self,prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (ne_of_mem_erase hi)]]
      have a : ((e x) ! : ℚ) ≠ 0 := by exact_mod_cast (e x).factorial_ne_zero
      have a' : ((e x - k) ! : ℚ) ≠ 0 := by exact_mod_cast (e x - k).factorial_ne_zero
      have := Nat.factorial_mul_descFactorial c
      have q : ((e x - k) ! : ℚ) * ((e x).descFactorial k : ℚ) = (e x) ! := by exact_mod_cast this
      have w : ((e x - k) ! : ℚ)⁻¹ = ((e x) ! : ℚ)⁻¹ * ((e x).descFactorial k : ℚ) := by
        field_simp; linarith
      rw [w]; ring
    rw [f,term]
    ring
  · rw [fillings_neg m _ (i:=x)]
    · rw [term,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    · unfold bump; rw [Function.update_self]; dsimp only; omega

end SignLaws.Long
