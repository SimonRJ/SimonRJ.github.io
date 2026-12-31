import SignLaws.MasterKernel
import Hopkins.TCFarSharp

/-!
# The added parts when many nodes of the core are out of place

On circles of radius `1/(N n)` the integral over the added nodes costs no more than the
factor that the exterior estimate of the core can pay. The core estimate is used with a
padded number of removed ones.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter

/-- The column whose number of ones is raised so that removing `D` ones has the same
effect as removing `d` ones before. -/
def pad (f : ℕ → ℕ) (d D k : ℕ) : ℕ := if k = 1 then f 1 - d + D else f k

theorem omit_pad (f : ℕ → ℕ) (d D : ℕ) : omitOnes (pad f d D) D = omitOnes f d := by
  funext k
  unfold omitOnes pad
  split
  · next h => subst h; simp
  · rfl

theorem omit_low (f : ℕ → ℕ) (d D : ℕ) (hD : 1 ≤ D) :
    omitOnes (lowProfile D (pad f d D)) D = omitOnes (lowProfile D f) d := by
  funext k
  unfold omitOnes lowProfile pad
  by_cases h : k = 1
  · subst h; simp [hD]
  · simp [h]

theorem high_pad (f : ℕ → ℕ) (d D : ℕ) (hD : 1 ≤ D) :
    highProfile D (pad f d D) = highProfile D f := by
  funext k
  unfold highProfile pad
  by_cases h : k = 1
  · subst h; simp [hD]
  · simp [h]

theorem pad_zero {f : ℕ → ℕ} {d D : ℕ} (h : d < f 1) (k : ℕ) : pad f d D k ≠ 0 ↔ f k ≠ 0 := by
  unfold pad
  split
  · next e => subst e; omega
  · rfl

/-- The price of the added parts, apart from the factor in the core estimate. -/
def toll (T : List ℕ) : ℝ := 2^(T.length*T.length) * (T.length:ℝ)^T.sum

theorem toll_pos {T : List ℕ} (h : 0 < T.length) : 0 < toll T := by
  unfold toll
  have : (0:ℝ) < T.length := Nat.cast_pos.mpr h
  positivity

theorem farFactor_mono {r n d D : ℕ} (hn : 1 ≤ n) (h : d ≤ D) : farFactor r n d ≤ farFactor r n D := by
  unfold farFactor
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_right₀ _ h
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b : (0:ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith

theorem far (A : Layout) (T : List ℕ) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (C : ℕ → ℝ)
    (z : Fin A.H.length → ℂˣ) (hT : 0 < T.length) (hr : 1 ≤ A.H.length) (hrn : A.H.length ≤ n)
    (hf : ∑ k ∈ range n, f (k+1) ≤ n) (hd : T.sum ≤ f 1)
    (h1 : 1 ≤ tailDegree A.first A.second L) (hD : T.sum ≤ tailDegree A.first A.second L)
    (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) (hz₁ : ‖tracePower z 1‖ ≤ 2*(A.H.length:ℝ))
    (hC : ∀ k, 1 ≤ k → k ≤ tailDegree A.first A.second L → 0 < omitOnes f T.sum k →
      Real.exp (1/2) ≤ C k) :
    ‖coreWeyl A z * inner T n f z‖ ≤ toll T *
      (farFactor A.H.length n (tailDegree A.first A.second L) *
        farSharp A L n (pad f T.sum (tailDegree A.first A.second L)) C z) := by
  let D := tailDegree A.first A.second L
  let d := T.sum
  let N := T.length
  let r := A.H.length
  let l := lowProfile D f
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have Np : (1:ℝ) ≤ N := by exact_mod_cast hT
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let ρ : ℝ := 1/(N*n)
  have hρ : 0 < ρ := by unfold ρ; positivity
  let B := ∏ k ∈ range n, lowMajorant (‖tracePower z (k+1)‖) (C (k+1)) (omitOnes l d (k+1))
  have lf : l 1 = f 1 := if_pos h1
  have hl' : ∑ k ∈ range n, l (k+1) ≤ n := by
    refine le_trans (sum_le_sum ?_) hf
    intro i _
    unfold l lowProfile
    split <;> omega
  have hC' (k : ℕ) (hk : 1 ≤ k) (_ : k ≤ n) (ho : 0 < omitOnes l d k) :
      Real.exp (1/2) ≤ C k := by
    by_cases h : k ≤ D
    · apply hC k hk h
      simpa only [omitOnes,l,lowProfile,if_pos h] using ho
    · simp [omitOnes,l,lowProfile,h] at ho
  have main := tc_padded_prod_active (n := n) (D := d) (r := r) (ρ := 1/(n:ℝ))
    (x := fun k => ‖tracePower z k‖) (C := C) (f := l) hn (Nat.one_le_cast.mpr hr) (by positivity)
    (by rw [div_le_one np]; exact n1) (fun _ => norm_nonneg _) hC' hl' (by rw [lf]; exact hd) hz₁
  have e8 : 8*(1/(n:ℝ))*n = 8 := by field_simp
  rw [e8] at main
  have small : ∏ k ∈ range n, (‖tracePower z (k+1)‖ + N*ρ^(k+1))^(l (k+1)) ≤
      ∏ k ∈ range n, (‖tracePower z (k+1)‖ + 8*(1/(n:ℝ))^(k+1))^(l (k+1)) := by
    refine prod_le_prod (fun _ _ => by positivity) fun k _ => ?_
    refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) _
    have e : (N:ℝ)*ρ^(k+1) = (1/(n:ℝ))^(k+1) * ((N:ℝ)*(1/(N:ℝ))^(k+1)) := by
      have : ρ = (1/(n:ℝ))*(1/(N:ℝ)) := by unfold ρ; rw [div_mul_div_comm,one_mul,mul_comm (n:ℝ)]
      rw [this,mul_pow]; ring
    have q : (N:ℝ)*(1/(N:ℝ))^(k+1) ≤ 1 := by
      rw [pow_succ,mul_comm _ (1/(N:ℝ)),← mul_assoc,mul_one_div_cancel (by positivity),one_mul]
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact Np)
    rw [e]
    have := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (1/(n:ℝ))^(k+1))
    have p : 0 ≤ (1/(n:ℝ))^(k+1) := by positivity
    linarith
  have cross : (1+ρ*2)^(N*r) ≤ Real.exp 16 := by
    have h : 1+ρ*2 ≤ Real.exp (ρ*2) := (add_comm _ _).trans_le (Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hr' : (r:ℝ) ≤ n := by exact_mod_cast hrn
    have : ((N*r:ℕ):ℝ)*(ρ*2) = 2*((r:ℝ)/n) := by
      unfold ρ; push_cast; field_simp; ring
    rw [this]
    have := (div_le_one np).mpr hr'
    linarith
  have h := inner_radius T n l z hρ hz
  have pd : (ρ^d)⁻¹ = (N:ℝ)^d*(n:ℝ)^d := by
    unfold ρ; rw [one_div,inv_pow,inv_inv,mul_pow]
  have low : ‖inner T n l z‖ ≤ toll T * (farFactor r n D * B) := by
    refine h.trans ?_
    change (ρ^d)⁻¹ * 2^(N*N) * (1+ρ*2)^(N*r) *
      ∏ k ∈ range n, (‖tracePower z (k+1)‖ + N*ρ^(k+1))^(l (k+1)) ≤ _
    have B0 : 0 ≤ B := by
      have := (prod_nonneg fun k _ => by positivity : 0 ≤ ∏ k ∈ range n,
        (‖tracePower z (k+1)‖ + 8*(1/(n:ℝ))^(k+1))^(l (k+1))).trans main
      exact nonneg_of_mul_nonneg_right this (by positivity)
    calc
      _ ≤ (ρ^d)⁻¹ * 2^(N*N) * Real.exp 16 * ((2*(r:ℝ)+8)^d * Real.exp 8 * B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left cross (by positivity)) (small.trans main)
          (prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = toll T * ((Real.exp 24 * ((n:ℝ)*(2*(r:ℝ)+8))^d) * B) := by
        rw [pd,show (24:ℝ) = 16+8 by norm_num,Real.exp_add,mul_pow]
        unfold toll; ring
      _ ≤ toll T * (farFactor r n d * B) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ B0) (toll_pos hT).le
        unfold farFactor
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_mul_of_one_le_right (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (farFactor_mono hn hD) B0) (toll_pos hT).le
  rw [inner_truncate T n f z hD hz,farSharp,farMajor,high_pad f d D h1,omit_low f d D h1]
  change ‖coreWeyl A z * (inner T n l z * corePowers n (highProfile D f) z)‖ ≤
    toll T * (farFactor r n D * (‖coreWeyl A z‖ * B * ‖corePowers n (highProfile D f) z‖))
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ‖coreWeyl A z‖ * (toll T * (farFactor r n D * B) * ‖corePowers n (highProfile D f) z‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end SignLaws.Master
