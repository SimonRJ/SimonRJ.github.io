import SignLaws.Count
import FermionGram

/-!
# Hook coefficients

The coefficient of the Frobenius formula at the exponent `staircase + n·eᵢ` is,
up to a sign, the character of the hook `(n-i, 1ⁱ)`. Removal of one cycle gives
a recursion with two terms, and the hook and its transpose are related by the
sign of the permutation.
-/
noncomputable section
open Equiv Finset OPAC038 OPAC038.Fermion OPAC038.FrobeniusPoly OPAC038.SignCharacter
open OPAC038.CycleWeights
open scoped Classical
namespace SignLaws.Hook

variable {r n k : ℕ}

/-- The numerator of the Frobenius formula for a cycle type. -/
def A (r n : ℕ) (f : ProfileFn) : Poly r := vandermonde r * allCycles r n f

/-- `r, r-1, …, 0` with `n` added at the position `i`. -/
def point (r n i : ℕ) : E r := fun j => ((r - j.val : ℕ) : ℤ) + if j.val = i then (n : ℤ) else 0

def D (r n i : ℕ) (f : ProfileFn) : ℤ := A r n f (point r n i)

/-- Antisymmetric coefficients that vanish at vectors with a negative entry. -/
def Alt (P : Poly r) : Prop :=
  (∀ (σ : Perm (Fin (r+1))) x, P (x ∘ σ) = sg σ * P x) ∧ ∀ x, ¬ NN x → P x = 0

theorem alt_base : Alt (vandermonde r) := by
  refine ⟨fun σ x => ?_,fun x hx => ?_⟩
  · rw [vacuum,vacuum,K_first_permute]
  · rw [vacuum,K_left _ _ hx]

theorem Alt.mul {P : Poly r} (h : Alt P) (k : ℕ) : Alt (P * powers r k) := by
  refine ⟨fun σ x => ?_,fun x hx => ?_⟩
  · rw [lowering,lowering,mul_sum,← Equiv.sum_comp σ (fun i => sg σ * P (lower x i k))]
    refine sum_congr rfl fun i _ => ?_
    have a : lower (x ∘ σ) i k = lower x (σ i) k ∘ σ := by
      funext j
      simp [lower,σ.injective.eq_iff]
    rw [a,h.1]
  · rw [lowering]
    exact sum_eq_zero fun i _ => h.2 _ (lower_nn x hx i k)

theorem alt_all (r n : ℕ) (f : ProfileFn) : Alt (A r n f) := by
  unfold A
  rw [Virtual.by_profile]
  generalize expand n f = s
  induction s using Multiset.induction_on with
  | empty => simpa using alt_base
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comm (powers r a),← mul_assoc]
    exact ih.mul a

theorem Alt.tie {P : Poly r} (h : Alt P) {x : E r} {i j : Fin (r+1)} (ne : i ≠ j)
    (e : x i = x j) : P x = 0 := by
  have b : x ∘ swap i j = x := by
    funext l
    by_cases hi : l = i
    · subst hi; simp [e]
    by_cases hj : l = j
    · subst hj; simp [e]
    simp [swap_apply_of_ne_of_ne hi hj]
  have z := h.1 (swap i j) x
  rw [b,sg_swap ne,neg_one_mul] at z
  omega

/-- Removal of a cycle of length `k`. -/
theorem D_add (hk : 1 ≤ k) (kn : k ≤ n) {i : ℕ} (hi : i ≤ r) {f : ProfileFn}
    (hf : OPAC038.Profile (n-k) f) :
    D r n i (CycleWeights.add k f) =
      D r (n-k) i f - if k ≤ i then D r (n-k) (i-k) f else 0 := by
  have alt := alt_all r (n-k) f
  have e : D r n i (CycleWeights.add k f) =
      ∑ j, A r (n-k) f (lower (point r n i) j k) := by
    unfold D A
    rw [insert_cycle r hk kn hf,← mul_assoc,lowering]
  have term (j : Fin (r+1)) : A r (n-k) f (lower (point r n i) j k) =
      (if j = ⟨i,by omega⟩ then D r (n-k) i f else 0) -
        (if j.val + k = i then D r (n-k) (i-k) f else 0) := by
    by_cases h1 : j.val = i
    · rw [if_pos (Fin.ext h1),if_neg (by omega),sub_zero]
      unfold D
      congr 1
      funext l
      unfold lower point
      by_cases a : l = j
      · subst a; simp only [h1,if_true]; push_cast [Nat.cast_sub kn]; ring
      · have : l.val ≠ i := fun q => a (Fin.ext (q.trans h1.symm))
        simp [a,this]
    · rw [if_neg (fun q => h1 (congrArg Fin.val q)),zero_sub]
      by_cases h2 : j.val + k = i
      · rw [if_pos h2]
        let u : Fin (r+1) := ⟨i,by omega⟩
        have ne : u ≠ j := fun q => h1 (congrArg Fin.val q).symm
        have s : lower (point r n i) j k = point r (n-k) (i-k) ∘ swap u j := by
          funext l
          by_cases a : l = j
          · subst a
            rw [Function.comp_apply,swap_apply_right]
            unfold lower point
            have : i ≠ i-k := by omega
            simp only [if_true,if_neg h1,u,if_neg this]
            omega
          · by_cases b : l = u
            · subst b
              rw [Function.comp_apply,swap_apply_left]
              unfold lower point
              have : j.val = i-k := by omega
              simp only [if_neg a,if_pos this,u,if_true]
              omega
            · rw [Function.comp_apply,swap_apply_of_ne_of_ne b a]
              unfold lower point
              have p : l.val ≠ i := fun q => b (Fin.ext q)
              have q : l.val ≠ i-k := fun q => a (Fin.ext (by omega))
              simp [a,p,q]
        rw [s,alt.1,sg_swap ne,neg_one_mul]
        rfl
      · rw [if_neg h2,neg_zero]
        by_cases h3 : j.val + k ≤ r
        · refine alt.tie (i:=j) (j:=⟨j.val+k,by omega⟩) (fun q => ?_) ?_
          · have := congrArg Fin.val q; simp only at this; omega
          · unfold lower point
            have a : (⟨j.val+k,by omega⟩ : Fin (r+1)) ≠ j := fun q => by
              have := congrArg Fin.val q; simp only at this; omega
            simp only [if_true,if_neg h1,if_neg h2,if_neg a]
            omega
        · refine alt.2 _ fun nn => ?_
          have := nn j
          unfold lower point at this
          simp only [if_true,if_neg h1] at this
          omega
  rw [e,sum_congr rfl fun j _ => term j,sum_sub_distrib,sum_ite_eq' univ]
  congr 1
  · simp
  · by_cases h : k ≤ i
    · rw [if_pos h,sum_eq_single (⟨i-k,by omega⟩ : Fin (r+1))]
      · rw [if_pos (by simp only; omega)]
      · intro b _ hb
        rw [if_neg fun q => hb (Fin.ext (by simp only; omega))]
      · simp
    · rw [if_neg h]
      exact sum_eq_zero fun j _ => if_neg (by omega)

theorem D_zero (r i : ℕ) (f : ProfileFn) : D r 0 i f = 1 := by
  have z : point r 0 i = fun j : Fin (r+1) => ((r-j.val : ℕ):ℤ) := by
    funext j; simp [point]
  have c : allCycles r 0 f = 1 := by simp [allCycles]
  rw [D,A,c,mul_one,z,vacuum,K_self]
  · exact fun j => Nat.cast_nonneg _
  · intro a b h
    have : ((r-a.val : ℕ):ℤ) = ((r-b.val : ℕ):ℤ) := h
    exact Fin.ext (by omega)

/-- There is no hook with a leg of length `n` or more. -/
theorem D_out {i : ℕ} (h1 : 1 ≤ n) (hn : n ≤ i) (hi : i ≤ r) (f : ProfileFn) :
    D r n i f = 0 := by
  refine (alt_all r n f).tie (i:=⟨i,by omega⟩) (j:=⟨i-n,by omega⟩) (fun q => ?_) ?_
  · have := congrArg Fin.val q; simp only at this; omega
  · unfold point
    have : i - n ≠ i := by omega
    simp only [if_true,if_neg this]
    omega

/-- Every nonempty cycle type contains a cycle. -/
theorem cases_add (h1 : 1 ≤ n) {f : ProfileFn} (hf : OPAC038.Profile n f) :
    ∃ k g, 1 ≤ k ∧ k ≤ n ∧ OPAC038.Profile (n-k) g ∧ f = CycleWeights.add k g := by
  have : ∃ k ∈ Icc 1 n, 0 < f k := by
    by_contra! h
    have w := hf.2.2
    rw [CycleWeights.weight_eq,sum_eq_zero fun k hk => by
      rw [Nat.le_zero.mp (h k hk),mul_zero]] at w
    omega
  obtain ⟨k,hk,hp⟩ := this
  obtain ⟨k1,kn⟩ := mem_Icc.mp hk
  have m : f ∈ (rows n).filter (fun g => k ≤ k*g k) :=
    mem_filter.mpr ⟨CycleWeights.mem.mpr hf,Nat.le_mul_of_pos_right _ hp⟩
  rw [inserted k1 kn] at m
  obtain ⟨g,hg,e⟩ := mem_image.mp m
  exact ⟨k,g,k1,kn,CycleWeights.mem.mp hg,e.symm⟩

theorem add_profile (hk : 1 ≤ k) (kn : k ≤ n) {f : ProfileFn}
    (hf : OPAC038.Profile (n-k) f) : OPAC038.Profile n (CycleWeights.add k f) := by
  have h := mem_image_of_mem (CycleWeights.add k) (CycleWeights.mem.mpr hf)
  rw [← inserted hk kn] at h
  exact CycleWeights.mem.mp (mem_filter.mp h).1

theorem parts_add (hk : 1 ≤ k) (kn : k ≤ n) {f : ProfileFn}
    (hf : OPAC038.Profile (n-k) f) :
    OPAC038.parts n (CycleWeights.add k f) = OPAC038.parts (n-k) f + 1 := by
  have eq : expand n (CycleWeights.add k f) = expand (n-k) f + {k} := by
    apply Multiset.ext.mpr
    intro i
    rw [Multiset.count_add,count_of_profile (add_profile hk kn hf),count_of_profile hf]
    by_cases e : i=k <;> simp [CycleWeights.add,Singletons.put,e]
  rw [← expand_card,← expand_card,eq,Multiset.card_add,Multiset.card_singleton]

/-- The hook with leg `0` is the trivial character. -/
theorem D_first (r : ℕ) {f : ProfileFn} (hf : OPAC038.Profile n f) : D r n 0 f = 1 := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst h; exact D_zero r 0 f
    obtain ⟨k,g,k1,kn,hg,rfl⟩ := cases_add h hf
    rw [D_add k1 kn (Nat.zero_le _) hg,if_neg (by omega),sub_zero]
    exact ih (n-k) (by omega) hg

/-- A hook and its transpose. -/
theorem D_flip {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (e : i+j+1 = n) {f : ProfileFn}
    (hf : OPAC038.Profile n f) :
    D r n j f = -(-1)^(OPAC038.parts n f) * D r n i f := by
  induction n using Nat.strong_induction_on generalizing f i j with
  | h n ih =>
    obtain ⟨k,g,k1,kn,hg,rfl⟩ := cases_add (by omega) hf
    rw [D_add k1 kn hi hg,D_add k1 kn hj hg,parts_add k1 kn hg]
    rcases Nat.eq_zero_or_pos (n-k) with h|h
    · have p0 : OPAC038.parts (n-k) g = 0 := by rw [h]; rfl
      rw [p0,if_neg (by omega),if_neg (by omega),h]
      rw [D_zero,D_zero]
      norm_num
    have a : (if k ≤ j then D r (n-k) (j-k) g else 0) =
        -(-1)^(OPAC038.parts (n-k) g) * D r (n-k) i g := by
      split
      · exact ih (n-k) (by omega) hi (by omega) (by omega) hg
      · rw [D_out h (by omega) hi]; ring
    have b : D r (n-k) j g =
        -(-1)^(OPAC038.parts (n-k) g) * (if k ≤ i then D r (n-k) (i-k) g else 0) := by
      split
      · exact ih (n-k) (by omega) (by omega) hj (by omega) hg
      · rw [D_out h (by omega) hj]; ring
    rw [a,b,pow_succ]
    ring

end SignLaws.Hook
