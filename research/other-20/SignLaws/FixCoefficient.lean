import SignLaws.LongCoefficient

/-!
# Characters on several cycles and fixed points

The coefficient of a product of power sums is computed by removing the cycles one after another.
-/
noncomputable section
open Finset Equiv
namespace SignLaws.Fix
open OPAC038 FrobeniusPoly SignLaws.Long
open scoped Nat

variable {r : ℕ}

/-- The alternating product times the power sums of a cycle type. -/
def cyc (r m : ℕ) : List ℕ → Poly r
  | [] => vandermonde r * powers r 1 ^ m
  | k :: ρ => cyc r m ρ * powers r k

theorem cyc_neg (m : ℕ) (ρ : List ℕ) (e : E r) {i : Fin (r+1)} (h : e i < 0) : cyc r m ρ e = 0 := by
  induction ρ generalizing e with
  | nil => exact fillings_neg m e h
  | cons k ρ ih =>
    rw [cyc,powers_coeff]
    refine sum_eq_zero fun x _ => ih _ ?_
    unfold bump
    by_cases d : i = x
    · subst d; rw [Function.update_self]; omega
    · rw [Function.update_of_ne d]; exact h

theorem multi_perm (m : ℕ) (a : E r) (τ : Perm (Fin (r+1))) : multi m (a ∘ τ) = multi m a := by
  unfold multi
  have h1 : (∀ i, 0 ≤ (a ∘ τ) i) ↔ ∀ i, 0 ≤ a i :=
    ⟨fun h i => by simpa using h (τ.symm i),fun h i => h _⟩
  have h2 : ∑ i, (a ∘ τ) i = ∑ i, a i := Equiv.sum_comp τ a
  have h3 : ∏ i, (((a ∘ τ) i).toNat ! : ℚ)⁻¹ = ∏ i, ((a i).toNat ! : ℚ)⁻¹ :=
    Equiv.prod_comp τ fun i => ((a i).toNat ! : ℚ)⁻¹
  simp only [h1,h2,h3]

theorem cyc_perm (m : ℕ) (ρ : List ℕ) (e : E r) (τ : Perm (Fin (r+1))) :
    ((cyc r m ρ (e ∘ τ) : ℤ) : ℚ) = ((Perm.sign τ : ℤ) : ℚ) * ((cyc r m ρ e : ℤ) : ℚ) := by
  induction ρ generalizing e with
  | nil =>
    simp only [cyc]
    rw [alternating_expand,alternating_expand,mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    refine sum_congr rfl fun σ _ => ?_
    have : e ∘ τ - (fun i => ((r-((Equiv.mulRight τ σ) i).val:ℕ):ℤ)) =
        (e - fun i => ((r-(σ i).val:ℕ):ℤ)) ∘ τ := by
      funext i; simp
    rw [this,multi_perm]
    simp only [Equiv.coe_mulRight,Perm.sign_mul]
    push_cast; ring
  | cons k ρ ih =>
    rw [cyc,powers_coeff,powers_coeff]
    push_cast
    rw [mul_sum]
    conv_rhs => rw [← Equiv.sum_comp τ]
    refine sum_congr rfl fun x _ => ?_
    rw [← ih]
    congr 3
    funext i
    simp only [bump,Function.comp,Function.update_apply,EmbeddingLike.apply_eq_iff_eq]

theorem cyc_same (m : ℕ) (ρ : List ℕ) (e : E r) {i j : Fin (r+1)} (n : i ≠ j) (h : e i = e j) :
    cyc r m ρ e = 0 := by
  have s := cyc_perm m ρ e (swap i j)
  have : e ∘ swap i j = e := by
    funext x
    simp only [Function.comp,swap_apply_def]
    split_ifs with a b
    · rw [a,h]
    · rw [b,h]
    · rfl
  rw [this,Perm.sign_swap n] at s
  push_cast at s
  have : ((cyc r m ρ e : ℤ) : ℚ) = 0 := by linarith
  exact_mod_cast this

/-- The common factor. -/
def nor (e : Fin (r+1) → ℕ) : ℚ := (∏ i, ((e i) ! : ℚ)⁻¹) * differences fun i => (e i : ℚ)

theorem nor_update (k : ℕ) (e : Fin (r+1) → ℕ) (inj : Function.Injective e) (x : Fin (r+1))
    (c : k ≤ e x) : nor (Function.update e x (e x - k)) = nor e * term e k x := by
  have u : (fun i => ((Function.update e x (e x - k) i : ℕ) : ℚ)) =
      Function.update (fun i => (e i:ℚ)) x ((e x:ℚ) - k) := by
    funext i
    by_cases d : i = x
    · subst d; rw [Function.update_self,Function.update_self]; push_cast [c]; ring
    · rw [Function.update_of_ne d,Function.update_of_ne d]
  unfold nor
  rw [u,differences_update _ _ _ (fun y hy d => hy (inj (by exact_mod_cast d.symm)))]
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

/-- The normalised value: remove one cycle after the other. -/
def val : List ℕ → (Fin (r+1) → ℕ) → ℚ
  | [], _ => 1
  | k :: ρ, e => ∑ x, term e k x * val ρ (Function.update e x (e x - k))

theorem coefficient (m : ℕ) (ρ : List ℕ) (e : Fin (r+1) → ℕ) (inj : Function.Injective e)
    (h : ∑ i, e i = ρ.sum + m + ∑ i : Fin (r+1), i.val) :
    ((cyc r m ρ (fun i => (e i:ℤ)) : ℤ) : ℚ) = (m ! : ℚ) * nor e * val ρ e := by
  classical
  induction ρ generalizing e with
  | nil =>
    simp only [cyc,val]
    rw [fillings m e (by simpa using h),nor]; ring
  | cons k ρ ih =>
    rw [cyc,powers_coeff,val,mul_sum]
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
      have s : ∑ i, Function.update e x (e x - k) i = ρ.sum + m + ∑ i : Fin (r+1), i.val := by
        rw [sum_update_of_mem (mem_univ x),sdiff_singleton_eq_erase]
        rw [← add_sum_erase _ _ (mem_univ x),List.sum_cons] at h
        omega
      rw [b]
      by_cases j : Function.Injective (Function.update e x (e x - k))
      · rw [ih _ j s,nor_update k e inj x c]; ring
      · rw [Function.Injective] at j
        push_neg at j
        obtain ⟨p,q,pq,n⟩ := j
        rw [cyc_same m ρ _ n (by rw [pq])]
        -- the term is zero as well
        have z : ∃ y, y ≠ x ∧ e y = e x - k := by
          by_cases d : p = x
          · subst d
            refine ⟨q,n.symm,?_⟩
            rwa [Function.update_self,Function.update_of_ne n.symm,eq_comm] at pq
          · by_cases d' : q = x
            · subst d'
              refine ⟨p,d,?_⟩
              rwa [Function.update_self,Function.update_of_ne d] at pq
            · rw [Function.update_of_ne d,Function.update_of_ne d'] at pq
              exact absurd (inj pq) n
        obtain ⟨y,y1,y2⟩ := z
        have : term e k x = 0 := by
          unfold term
          rw [prod_eq_zero (mem_erase.mpr ⟨y1,mem_univ y⟩),mul_zero]
          rw [y2]; push_cast [c]; simp
        rw [this]; simp
    · rw [cyc_neg m ρ _ (i:=x)]
      · rw [term,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
      · unfold bump; rw [Function.update_self]; dsimp only; omega

end SignLaws.Fix
