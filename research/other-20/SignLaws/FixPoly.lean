import SignLaws.FixSeries

/-!
# The sum over the beads as a polynomial in the power sums
-/
noncomputable section
open Finset PowerSeries
namespace SignLaws.Fix
open SignLaws.Long
open scoped Nat

/-- Polynomials in the power sums of the beads. -/
abbrev R := MvPolynomial ℕ ℚ

/-- The change of the `m`-th power sum under a shift by `k`. -/
def qp (k m : ℕ) : R := ∑ l ∈ Ico 1 m, MvPolynomial.C ((m.choose l:ℚ)*(k:ℚ)^(m-l)) * MvPolynomial.X l

/-- The coefficients of the generating function. -/
def cp (k : ℕ) : ℕ → R
  | 0 => 1
  | n+1 => -(MvPolynomial.C (1/((n:ℚ)+1)) * ∑ i : Fin (n+1), qp k (i.val+1) * cp k (n-i.val))
termination_by n => n
decreasing_by omega

theorem cp_succ (k n : ℕ) : cp k (n+1) =
    -(MvPolynomial.C (1/((n:ℚ)+1)) * ∑ i ∈ range (n+1), qp k (i+1) * cp k (n-i)) := by
  rw [cp,← Fin.sum_univ_eq_sum_range (fun i => qp k (i+1) * cp k (n-i))]

/-- The coefficients of the correction. -/
def bb (k u : ℕ) : ℚ := PowerSeries.coeff ℚ u (∏ i ∈ range k, lin ((i:ℚ)+1/2))

theorem bb_zero (k : ℕ) : bb k 0 = 1 := by
  unfold bb
  rw [coeff_zero_eq_constantCoeff_apply,map_prod]
  simp [lin_const]

/-- The weighted sum of the `m`-th powers of the beads. -/
def W (k m : ℕ) : R := -(MvPolynomial.C (1/(k:ℚ)) *
  ∑ u ∈ range (k+m+2), MvPolynomial.C (bb k u) * cp k (k+m+1-u))

variable {r : ℕ}

/-- The centred place of a bead. -/
def pl (r j : ℕ) : ℚ := (j:ℚ) - (r+1) + 1/2

/-- The power sums of the beads, minus those of the empty partition. -/
def pm (e : Fin (r+1) → ℕ) (l : ℕ) : ℚ := ∑ i, pl r (e i)^l - ∑ i : Fin (r+1), pl r i.val^l

theorem pl_ne (r j : ℕ) : pl r j ≠ 0 := by
  unfold pl
  intro h
  have : (2*(j:ℤ) - 2*(r+1) + 1 : ℚ) = 0 := by push_cast; linarith
  have : (2*(j:ℤ) - 2*(r+1) + 1 : ℤ) = 0 := by exact_mod_cast this
  omega

theorem pl_inj {r i j : ℕ} (h : pl r i = pl r j) : i = j := by
  unfold pl at h
  have : (i:ℚ) = j := by linarith
  exact_mod_cast this

theorem pow_shift (x : ℚ) (k m : ℕ) : (x+k)^m - x^m = ∑ l ∈ range m, (m.choose l:ℚ)*(k:ℚ)^(m-l)*x^l := by
  rw [add_pow,sum_range_succ]
  simp only [Nat.choose_self,Nat.sub_self,pow_zero,mul_one,Nat.cast_one,add_sub_cancel_right]
  exact sum_congr rfl fun l _ => by ring

theorem qp_eval (e : Fin (r+1) → ℕ) (k m : ℕ) : MvPolynomial.eval (pm e) (qp k m) =
    ∑ i, ((pl r (e i)+k)^m - pl r (e i)^m) - ∑ i : Fin (r+1), ((pl r i.val+k)^m - pl r i.val^m) := by
  simp_rw [pow_shift]
  rw [sum_comm,sum_comm (s:=univ),← sum_sub_distrib]
  unfold qp
  rw [map_sum]
  have a : ∑ l ∈ range m, (∑ i, (m.choose l:ℚ)*(k:ℚ)^(m-l)*pl r (e i)^l -
      ∑ i : Fin (r+1), (m.choose l:ℚ)*(k:ℚ)^(m-l)*pl r i.val^l) =
      ∑ l ∈ range m, (m.choose l:ℚ)*(k:ℚ)^(m-l)*pm e l := by
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_sum,← mul_sum,← mul_sub]; rfl
  rw [a]
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · simp
  · rw [range_eq_Ico,sum_eq_sum_Ico_succ_bot hm]
    have : pm e 0 = 0 := by simp [pm]
    rw [this,mul_zero,zero_add]
    exact sum_congr rfl fun l _ => by simp

/-- The generating function. -/
def Q (e : Fin (r+1) → ℕ) (k : ℕ) : ℚ⟦X⟧ :=
  ((∏ i, lin (pl r (e i)+k)) * ∏ i : Fin (r+1), lin (pl r i.val)) *
    ((∏ i, lin (pl r (e i))) * ∏ i : Fin (r+1), lin (pl r i.val+k))⁻¹

theorem prod_const {ι : Type*} (u : Finset ι) (a : ι → ℚ) :
    constantCoeff ℚ (∏ i ∈ u, lin (a i)) = 1 := by rw [map_prod]; simp [lin_const]

theorem Q_coeff (e : Fin (r+1) → ℕ) (k n : ℕ) :
    PowerSeries.coeff ℚ n (Q e k) = MvPolynomial.eval (pm e) (cp k n) := by
  have D0 : constantCoeff ℚ ((∏ i, lin (pl r (e i))) * ∏ i : Fin (r+1), lin (pl r i.val+k)) ≠ 0 := by
    rw [map_mul,prod_const,prod_const]; norm_num
  have ld := (((LD.prod univ (fun i => lin (pl r (e i)+k)) _ fun i _ => lin_LD _).mul
    (LD.prod univ (fun i : Fin (r+1) => lin (pl r i.val)) _ fun i _ => lin_LD _)).mul
    (((LD.prod univ (fun i => lin (pl r (e i))) _ fun i _ => lin_LD _).mul
      (LD.prod univ (fun i : Fin (r+1) => lin (pl r i.val+k)) _ fun i _ => lin_LD _)).inv D0))
  change LD (Q e k) _ at ld
  have g0 (a : ℚ) : constantCoeff ℚ (geo a) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [geo]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,Q,map_mul,map_mul,prod_const,prod_const,
        PowerSeries.constantCoeff_inv,map_mul,prod_const,prod_const,cp]
      simp
    | succ n =>
      have h := ld.coeff (by simp [map_sum,g0]) n
      have n0 : (n:ℚ)+1 ≠ 0 := by positivity
      rw [cp_succ,map_neg,map_mul,MvPolynomial.eval_C,map_sum]
      have : PowerSeries.coeff ℚ (n+1) (Q e k) = (1/((n:ℚ)+1))*(((n:ℚ)+1)*PowerSeries.coeff ℚ (n+1) (Q e k)) := by
        field_simp
      rw [this,h,← mul_neg,← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [map_mul,← ih (n-i) (by omega),qp_eval,← neg_mul]
      congr 1
      have gc (a : ℚ) : PowerSeries.coeff ℚ (i+1) (geo a) = a^(i+1) := by simp [geo]
      simp only [map_add,map_neg,map_sum,gc]
      rw [sum_sub_distrib,sum_sub_distrib,sum_neg_distrib,sum_neg_distrib,sum_neg_distrib,sum_neg_distrib]
      ring

/-- Cancellation for the empty partition. -/
theorem vacuum (k s : ℕ) : (∏ u ∈ range k, lin (-((s:ℚ)-1/2-u))) *
      ∏ j ∈ range s, lin ((j:ℚ)-s+1/2+k) =
    (∏ u ∈ range k, lin ((u:ℚ)+1/2)) * ∏ j ∈ range s, lin ((j:ℚ)-s+1/2) := by
  have flip (a : ℚ) (s : ℕ) : ∏ j ∈ range s, lin ((j:ℚ)-s+a) = ∏ j ∈ range s, lin (-((j:ℚ)+1)+a) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    congr 1
    rw [show s-1-j = s-(j+1) by omega,Nat.cast_sub (by omega)]; push_cast; ring
  have f1 := flip (1/2+k) s
  simp only [← add_assoc] at f1
  rw [f1,flip]
  clear f1
  induction s with
  | zero =>
    simp only [range_zero,prod_empty,mul_one]
    exact prod_congr rfl fun u _ => by congr 1; push_cast; ring
  | succ s ih =>
    have t : (∏ u ∈ range k, lin (-(((s+1:ℕ):ℚ)-1/2-u))) * lin (-((s:ℚ)+1)+1/2+k) =
        (∏ u ∈ range k, lin (-((s:ℚ)-1/2-u))) * lin (-((s:ℚ)+1)+1/2) := by
      have a := prod_range_succ (fun u : ℕ => lin (-(((s+1:ℕ):ℚ)-1/2-u))) k
      have b := prod_range_succ' (fun u : ℕ => lin (-(((s+1:ℕ):ℚ)-1/2-u))) k
      rw [a] at b
      convert b using 2
      · congr 1; push_cast; ring
      · exact prod_congr rfl fun u _ => by congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [prod_range_succ,prod_range_succ]
    linear_combination (∏ j ∈ range s, lin (-((j:ℚ)+1)+1/2+k))*t + lin (-((s:ℚ)+1)+1/2)*ih

/-- **The sum over the beads.** -/
theorem residue (e : Fin (r+1) → ℕ) (inj : Function.Injective e) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∑ i, term e k i * pl r (e i)^m = MvPolynomial.eval (pm e) (W k m) := by
  classical
  have k0 : (k:ℚ) ≠ 0 := by positivity
  set x := fun i => pl r (e i)
  have xi : Function.Injective x := fun i j h => inj (pl_inj h)
  have x0 (i) : x i ≠ 0 := pl_ne _ _
  set f : ℚ → Polynomial ℚ := fun a => 1 - Polynomial.C a * Polynomial.X
  have fl (a : ℚ) : ((f a : Polynomial ℚ) : ℚ⟦X⟧) = lin a := by
    unfold f lin
    rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X]
  have fd (a : ℚ) : (f a).natDegree ≤ 1 := by
    have : f a = Polynomial.C (-a) * Polynomial.X + Polynomial.C 1 := by
      unfold f; rw [Polynomial.C_neg,Polynomial.C_1]; ring
    rw [this]; exact Polynomial.natDegree_linear_le
  set M : Polynomial ℚ := (∏ u ∈ range k, f (-(((r+1:ℕ):ℚ)-1/2-u))) * ∏ i, f (x i+k)
  have Md : M.natDegree ≤ k + Fintype.card (Fin (r+1)) := by
    refine Polynomial.natDegree_mul_le.trans (add_le_add ?_ ?_)
    · exact (Polynomial.natDegree_prod_le _ _).trans ((sum_le_sum fun u _ => fd _).trans (by simp))
    · exact (Polynomial.natDegree_prod_le _ _).trans ((sum_le_sum fun u _ => fd _).trans (by simp))
  have Mc : (M:ℚ⟦X⟧) = (∏ u ∈ range k, lin (-(((r+1:ℕ):ℚ)-1/2-u))) * ∏ i, lin (x i+k) := by
    unfold M
    rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_mul,map_prod,map_prod]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply,fl]
  have pf := partial_fractions x xi x0 M k Md (k+m+1) (by omega)
  -- the left side of the partial fractions
  have L : (M:ℚ⟦X⟧) * (∏ i, lin (x i))⁻¹ = (∏ u ∈ range k, lin ((u:ℚ)+1/2)) * Q e k := by
    have v := vacuum k (r+1)
    have v1 : ∏ j ∈ range (r+1), lin ((j:ℚ)-(r+1:ℕ)+1/2+k) = ∏ i : Fin (r+1), lin (pl r i.val+k) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => lin ((j:ℚ)-(r+1:ℕ)+1/2+k))]
      exact prod_congr rfl fun i _ => by unfold pl; push_cast; rfl
    have v2 : ∏ j ∈ range (r+1), lin ((j:ℚ)-(r+1:ℕ)+1/2) = ∏ i : Fin (r+1), lin (pl r i.val) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => lin ((j:ℚ)-(r+1:ℕ)+1/2))]
      exact prod_congr rfl fun i _ => by unfold pl; push_cast; rfl
    rw [v1,v2] at v
    have c := PowerSeries.mul_inv_cancel (∏ i : Fin (r+1), lin (pl r i.val+k))
      (by rw [prod_const]; exact one_ne_zero)
    rw [Mc,Q,PowerSeries.mul_inv_rev]
    linear_combination (∏ i, lin (x i+k))*(∏ i, lin (x i))⁻¹*(∏ i : Fin (r+1), lin (pl r i.val+k))⁻¹*v
      - (∏ u ∈ range k, lin (-(((r+1:ℕ):ℚ)-1/2-u)))*(∏ i, lin (x i+k))*(∏ i, lin (x i))⁻¹*c
  rw [L,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at pf
  have right : ∑ i, M.eval (x i)⁻¹ / (∏ j ∈ univ.erase i, (1 - x j/x i)) * (x i)^(k+m+1) =
      -(k:ℚ) * ∑ i, term e k i * x i^m := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have xn := x0 i
    have fe (a : ℚ) : (f a).eval (x i)⁻¹ * x i = x i - a := by
      unfold f
      rw [Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_X]
      field_simp
    have M1 : (∏ u ∈ range k, f (-(((r+1:ℕ):ℚ)-1/2-u))).eval (x i)⁻¹ * (x i)^k =
        ((e i).descFactorial k : ℚ) := by
      have p : (x i)^k = ∏ _u ∈ range k, x i := by simp
      rw [Polynomial.eval_prod,p,← prod_mul_distrib,← descPochhammer_eval_eq_descFactorial,
        descPochhammer_eval_eq_prod_range]
      refine prod_congr rfl fun u _ => ?_
      rw [fe]; unfold x pl; push_cast; ring
    have M2 : (∏ j, f (x j+k)).eval (x i)⁻¹ * (x i)^(r+1) = -(k:ℚ) * ∏ j ∈ univ.erase i, (x i - k - x j) := by
      have p : (x i)^(r+1) = ∏ _j : Fin (r+1), x i := by simp
      rw [Polynomial.eval_prod,p,← prod_mul_distrib,← mul_prod_erase _ _ (mem_univ i)]
      congr 1
      · rw [fe]; ring
      · exact prod_congr rfl fun j _ => by rw [fe]; ring
    have M3 : (∏ j ∈ univ.erase i, (1 - x j/x i)) * (x i)^r = ∏ j ∈ univ.erase i, (x i - x j) := by
      have p : (x i)^r = ∏ _j ∈ univ.erase i, x i := by simp
      rw [p,← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by field_simp
    have nz : ∏ j ∈ univ.erase i, (x i - x j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => ne_of_mem_erase hj (xi h).symm
    have nz' : ∏ j ∈ univ.erase i, (1 - x j/x i) ≠ 0 := fun h => nz (by rw [← M3,h,zero_mul])
    have T : term e k i = ((e i).descFactorial k : ℚ) *
        ((∏ j ∈ univ.erase i, (x i - k - x j))/∏ j ∈ univ.erase i, (x i - x j)) := by
      unfold term
      rw [← prod_div_distrib]
      congr 1
      refine prod_congr rfl fun j _ => ?_
      unfold x pl; congr 1 <;> ring
    rw [T,← M1,← M3]
    unfold M
    rw [Polynomial.eval_mul]
    have M2' : (∏ j, f (x j+k)).eval (x i)⁻¹ * (x i)^r * x i =
        -(k:ℚ) * ∏ j ∈ univ.erase i, (x i - k - x j) := by rw [mul_assoc,← pow_succ]; exact M2
    have xr : (x i)^r ≠ 0 := pow_ne_zero _ xn
    rw [div_mul_eq_mul_div,div_eq_iff nz']
    have : (∏ j ∈ univ.erase i, (x i - k - x j)) = -(1/(k:ℚ))*((∏ j, f (x j+k)).eval (x i)⁻¹ * (x i)^r * x i) := by
      rw [M2']; field_simp
    rw [this,pow_add,pow_add,pow_one]
    field_simp
    ring
  rw [right] at pf
  unfold W
  rw [map_neg,map_mul,MvPolynomial.eval_C,map_sum]
  have s : ∑ u ∈ range (k+m+2), MvPolynomial.eval (pm e) (MvPolynomial.C (bb k u) * cp k (k+m+1-u)) =
      -(k:ℚ) * ∑ i, term e k i * x i^m := by
    rw [← pf]
    refine sum_congr rfl fun u _ => ?_
    rw [map_mul,MvPolynomial.eval_C,Q_coeff]; rfl
  rw [s]
  have : -(1/(k:ℚ) * (-(k:ℚ) * ∑ i, term e k i * x i^m)) = ∑ i, term e k i * x i^m := by
    rw [← mul_assoc]; field_simp
  rw [this]

end SignLaws.Fix
