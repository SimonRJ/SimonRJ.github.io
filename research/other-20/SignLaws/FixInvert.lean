import SignLaws.FixChar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The central limit theorem for the beads of a random partition

The number of beads and their sum are fixed by a Fourier integral in two variables. By dominated
convergence every polynomial statistic is asymptotically normal.
-/
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Real
namespace SignLaws.Fix
open SignLaws.Long OPAC038 OPAC038.Singletons OPAC038.Tilt OPAC038.Tilt.ExactDegree

/-! ### The scale -/

abbrev LS (n : ℕ) : ℕ := lengthScale n

theorem LS_low (n : ℕ) : √(n:ℝ) ≤ Shape.al*LS n := by
  have := (length_bounds n).1
  rw [div_le_iff₀ (show 0 < Limit.alpha from Shape.al_pos)] at this
  rw [mul_comm]; exact this
theorem LS_high (n : ℕ) : Shape.al*LS n ≤ √(n:ℝ)+Shape.al := by
  have a := Shape.al_pos
  have := (length_bounds n).2
  have h := mul_lt_mul_of_pos_left this a
  have e : Shape.al*(√(n:ℝ)/Limit.alpha+1) = √(n:ℝ)+Shape.al := by
    change Shape.al*(√(n:ℝ)/Shape.al+1) = _
    field_simp
  rw [e] at h; exact h.le

theorem sqrt_n : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop := sqrt_top.comp tendsto_natCast_atTop_atTop

theorem LS_top : Tendsto (fun n => (LS n:ℝ)) atTop atTop := by
  have a := Shape.al_pos
  refine tendsto_atTop_mono (fun n => ?_) (sqrt_n.atTop_div_const a)
  rw [div_le_iff₀ a,mul_comm]; exact LS_low n

theorem LS_ratio : Tendsto (fun n : ℕ => (n:ℝ)/LS n) atTop atTop := by
  have a := Shape.al_pos
  refine tendsto_atTop_mono' _ ?_ (sqrt_n.atTop_mul_const (show 0 < Shape.al/2 by positivity))
  filter_upwards [sqrt_n.eventually_ge_atTop Shape.al,LS_top.eventually_ge_atTop 1] with n h1 h2
  have h := LS_high n
  have q : √(n:ℝ)*√(n:ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by linarith)]
  have : √(n:ℝ)*(Shape.al*LS n) ≤ √(n:ℝ)*(2*√(n:ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  nlinarith

theorem LS_sq (n : ℕ) : 0 ≤ Shape.al^2*(LS n:ℝ)^2 - n ∧ Shape.al^2*(LS n:ℝ)^2 - n ≤ 2*Shape.al^2*LS n := by
  have a := Shape.al_pos
  have q : √(n:ℝ)^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 := Real.sqrt_nonneg (n:ℝ)
  have h1 := LS_low n
  have h2 := LS_high n
  have e : Shape.al^2*(LS n:ℝ)^2 - n = (Shape.al*LS n - √(n:ℝ))*(Shape.al*LS n+√(n:ℝ)) := by
    linear_combination q
  rw [e]
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · calc _ ≤ Shape.al*(2*(Shape.al*LS n)) := by
          apply mul_le_mul <;> linarith
      _ = _ := by ring

/-- The mean energy is right up to a constant multiple of the scale. -/
theorem energy : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |me n (LS n) 1 - n| ≤ C*LS n := by
  obtain ⟨C,C0,hC⟩ := fd_sum 0
  set K := ∫ x in Set.Ioi (0:ℝ), fd 3 x
  have a := Shape.al_pos
  have fnn (l : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ fd l x := by unfold fd; positivity
  have K0 : 0 ≤ K := setIntegral_nonneg measurableSet_Ioi fun x hx => fnn 3 x (le_of_lt hx)
  refine ⟨2*C+32*K/Shape.al^4+2*Shape.al^2,?_⟩
  filter_upwards [LS_top.eventually_ge_atTop 1,sqrt_n.eventually_ge_atTop Shape.al,
    eventually_gt_atTop 0] with n L1 r1 n0
  have L0 : (0:ℝ) < LS n := by linarith
  have L0' : 0 < LS n := by exact_mod_cast L0
  have n0' : (0:ℝ) < n := by exact_mod_cast n0
  have hme := me_odd (n:=n) (l:=1) L0' odd_one
  have h := hC n (LS n) L1
  have sq := LS_sq n
  have hi := LS_high n
  have L2 : Shape.al^2*(LS n:ℝ)^2 ≤ 4*n := by
    have : Shape.al*LS n ≤ 2*√(n:ℝ) := by linarith
    have := pow_le_pow_left₀ (by positivity) this 2
    rw [mul_pow,mul_pow,Real.sq_sqrt n0'.le] at this
    linarith
  generalize (LS n:ℝ) = L at *
  have b0 : 0 < (n:ℝ)/L := by positivity
  have split : ∫ x in (0:ℝ)..(n/L), fd 1 x = Shape.al^2/2 - ∫ x in Set.Ioi ((n:ℝ)/L), fd 1 x := by
    have := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((fd_int 1).mono_set Set.Ioc_subset_Ioi_self) ((fd_int 1).mono_set (Set.Ioi_subset_Ioi b0.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi b0.le,← intervalIntegral.integral_of_le b0.le] at this
    have m := fd_mom odd_one
    rw [mom_two_one,mul_one] at m
    norm_num at m
    linarith
  have tail0 : 0 ≤ ∫ x in Set.Ioi ((n:ℝ)/L), fd 1 x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => fnn 1 x (b0.le.trans (le_of_lt hx))
  have tail : ∫ x in Set.Ioi ((n:ℝ)/L), fd 1 x ≤ (L/n)^2*K := by
    have i3 := (fd_int 3).mono_set (Set.Ioi_subset_Ioi b0.le)
    calc _ ≤ ∫ x in Set.Ioi ((n:ℝ)/L), (L/n)^2*fd 3 x := by
          refine setIntegral_mono_on ((fd_int 1).mono_set (Set.Ioi_subset_Ioi b0.le)) (i3.const_mul _)
            measurableSet_Ioi fun x hx => ?_
          have hx : (n:ℝ)/L < x := hx
          have x0 : 0 < x := b0.trans hx
          have one : 1 ≤ L/n*x := by
            rw [div_lt_iff₀ L0] at hx
            rw [div_mul_eq_mul_div,le_div_iff₀ n0']; linarith
          have : (L/n)^2*fd 3 x = fd 1 x*(L/n*x)^2 := by unfold fd; ring
          rw [this]
          exact le_mul_of_one_le_right (fnn 1 x x0.le) (one_le_pow₀ one)
      _ = (L/n)^2*∫ x in Set.Ioi ((n:ℝ)/L), fd 3 x := integral_const_mul _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set (fd_int 3) ?_ ?_) (by positivity)
          · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => fnn 3 x (le_of_lt hx))
          · exact (Set.Ioi_subset_Ioi b0.le).eventuallyLE
  rw [split] at h
  have up : 2*L^2*((L/n)^2*K) ≤ 32*K/Shape.al^4 := by
    have r : L^2/n ≤ 4/Shape.al^2 := by
      rw [div_le_div_iff₀ n0' (by positivity)]; linarith
    have := pow_le_pow_left₀ (by positivity) r 2
    have e1 : 2*L^2*((L/n)^2*K) = 2*K*(L^2/n)^2 := by ring
    have e2 : 32*K/Shape.al^4 = 2*K*(4/Shape.al^2)^2 := by ring
    rw [e1,e2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  set S := ∑ j ∈ range n, fd (0+1) ((0+(j:ℝ)+1/2)/L)/L
  set T := ∫ x in Set.Ioi ((n:ℝ)/L), fd 1 x
  have e : me n (LS n) 1 = 2*L^2*S := hme
  rw [e]
  have d : 2*L^2*S - n = 2*L^2*(S-(Shape.al^2/2-T)) - 2*L^2*T + (Shape.al^2*L^2-n) := by ring
  rw [d]
  have m1 : |2*L^2*(S-(Shape.al^2/2-T))| ≤ 2*C*L := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*L^2)]
    calc _ ≤ 2*L^2*(C/L) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp; ring
  have m2 : 2*L^2*T ≤ 32*K/Shape.al^4*L := by
    refine (mul_le_mul_of_nonneg_left tail (by positivity)).trans (up.trans ?_)
    exact le_mul_of_one_le_right (by positivity) L1
  have m3 : 0 ≤ 2*L^2*T := by positivity
  rw [abs_le] at m1 ⊢
  constructor <;> nlinarith [m1.1,m1.2,sq.1,sq.2]

/-! ### Orthogonality -/

theorem wave {r : ℝ} (hr : 0 < r) (a : ℤ) :
    ∫ t in Set.Icc (-(π*r)) (π*r), Complex.exp ((t*(a/r):ℝ)*Complex.I) = if a = 0 then (2*π*r:ℝ) else 0 := by
  have p := Real.pi_pos
  have pr : 0 < π*r := by positivity
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with h
  · subst h
    simp only [Int.cast_zero,zero_div,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
      intervalIntegral.integral_const,sub_neg_eq_add]
    rw [Complex.real_smul,mul_one]; congr 1; ring
  · have ac : (a:ℂ) ≠ 0 := by exact_mod_cast h
    have rc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have c : ((a:ℂ)/r*Complex.I) ≠ 0 := mul_ne_zero (div_ne_zero ac rc) Complex.I_ne_zero
    have e : ∀ t : ℝ, Complex.exp ((t*(a/r):ℝ)*Complex.I) = Complex.exp ((a:ℂ)/r*Complex.I*t) := fun t => by
      congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex c]
    have : Complex.exp ((a:ℂ)/r*Complex.I*((π*r:ℝ):ℂ)) = Complex.exp ((a:ℂ)/r*Complex.I*((-(π*r):ℝ):ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨a,?_⟩
      push_cast; field_simp; ring
    rw [this,sub_self,zero_div,Complex.ofReal_zero]

/-! ### The integral -/

/-- The scaled statistic of a polynomial. -/
def st (g : Polynomial ℝ) (n : ℕ) (B : Finset ℕ) : ℝ :=
  dev n (LS n) (fun i => g.eval (site n i/LS n)/√(LS n)) B

/-- The energy error. -/
def er (n : ℕ) : ℝ := me n (LS n) 1 - n

/-- The integrand after scaling. -/
def ig (g : Polynomial ℝ) (n : ℕ) (z : ℝ×ℝ) : ℂ :=
  pr n (LS n) (fun i => z.1/√(LS n)+z.2/(LS n*√(LS n))*site n i+g.eval (site n i/LS n)/√(LS n)) *
    Complex.exp ((z.2/(LS n*√(LS n))*er n:ℝ)*Complex.I)

/-- The domain after scaling. -/
def dom (n : ℕ) : Set (ℝ×ℝ) :=
  Set.Icc (-(π*√(LS n))) (π*√(LS n)) ×ˢ Set.Icc (-(π*(LS n*√(LS n)))) (π*(LS n*√(LS n)))

theorem dom_meas (n : ℕ) : MeasurableSet (dom n) := measurableSet_Icc.prod measurableSet_Icc

theorem ind_const {n : ℕ} (hn : 0 < n) : ∃ K : ℝ, 0 < K ∧ ∀ B ∈ beads n n, ind n (LS n) B = K := by
  refine ⟨_,?_,fun B hB => ind_beads (length_positive hn) hB⟩
  have : 0 < wall (LS n) n := prod_pos fun j _ => by positivity
  positivity

theorem occ_sum (n L : ℕ) : ∑ i ∈ range (2*n), occ n L i = n := by
  have := me_even (n:=n) (L:=L) (l:=0) (by decide)
  unfold me at this
  simp only [pow_zero,mul_one,sum_const,card_range,nsmul_eq_mul] at this
  linarith

theorem site_sum (n : ℕ) : ∑ i ∈ range n, site n i = (stair n:ℝ) - n^2 + n/2 := by
  unfold site stair
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_range]
  push_cast; simp only [nsmul_eq_mul]; ring

theorem ig_sum (g : Polynomial ℝ) (n : ℕ) (z : ℝ×ℝ) : ig g n z =
    ∑ B ∈ (range (2*n)).powerset, ((ind n (LS n) B:ℂ)*Complex.exp ((st g n B:ℝ)*Complex.I))*
      (Complex.exp ((z.1/√(LS n)*((B.card:ℝ)-n):ℝ)*Complex.I)*
       Complex.exp ((z.2/(LS n*√(LS n))*(∑ i ∈ B, site n i - ∑ i ∈ range n, site n i - n):ℝ)*Complex.I)) := by
  unfold ig
  rw [← pr_sum,sum_mul]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_assoc,mul_assoc]
  congr 1
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  rw [← add_mul,← add_mul,← add_mul]
  congr 1
  rw [← Complex.ofReal_add,← Complex.ofReal_add,← Complex.ofReal_add]
  congr 1
  unfold st dev er me
  simp only [pow_one]
  generalize z.1/√(LS n:ℝ) = a
  generalize z.2/(LS n*√(LS n:ℝ)) = b
  have o := occ_sum n (LS n)
  have e1 : ∑ i ∈ range (2*n), occ n (LS n) i*(a+b*site n i+g.eval (site n i/LS n)/√(LS n)) =
      a*n+b*∑ i ∈ range (2*n), occ n (LS n) i*site n i +
      ∑ i ∈ range (2*n), occ n (LS n) i*(g.eval (site n i/LS n)/√(LS n)) := by
    rw [← o,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ B, (a+b*site n i+g.eval (site n i/LS n)/√(LS n)) =
      a*B.card+b*∑ i ∈ B, site n i+∑ i ∈ B, g.eval (site n i/LS n)/√(LS n) := by
    rw [sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,nsmul_eq_mul]; ring
  rw [e1,e2]; ring

/-- **Fourier inversion** for the number of beads and their sum. -/
theorem inversion {n : ℕ} (hn : 0 < n) : ∃ K : ℝ, 0 < K ∧ ∀ g : Polynomial ℝ,
    ∫ z in dom n, ig g n z = K*∑ B ∈ beads n n, Complex.exp ((st g n B:ℝ)*Complex.I) := by
  obtain ⟨K,K0,hK⟩ := ind_const hn
  have L0 : (0:ℝ) < LS n := by exact_mod_cast length_positive hn
  have p := Real.pi_pos
  set r1 := √(LS n:ℝ)
  have r0 : 0 < r1 := Real.sqrt_pos.mpr L0
  set r2 := (LS n:ℝ)*r1
  have r20 : 0 < r2 := by positivity
  refine ⟨K*((2*π*r1)*(2*π*r2)),by positivity,fun g => ?_⟩
  have S (z : ℝ×ℝ) : ig g n z = ∑ B ∈ (range (2*n)).powerset,
      ((ind n (LS n) B:ℂ)*Complex.exp ((st g n B:ℝ)*Complex.I))*
      (Complex.exp ((z.1/r1*((B.card:ℝ)-n):ℝ)*Complex.I)*
       Complex.exp ((z.2/r2*(∑ i ∈ B, site n i - ∑ i ∈ range n, site n i - n):ℝ)*Complex.I)) := ig_sum g n z
  simp_rw [S]
  have cont (a b : ℝ) : Continuous fun z : ℝ×ℝ => Complex.exp ((z.1/r1*a:ℝ)*Complex.I)*
      Complex.exp ((z.2/r2*b:ℝ)*Complex.I) := by fun_prop
  have dc : IsCompact (dom n) := isCompact_Icc.prod isCompact_Icc
  rw [integral_finset_sum _ fun B _ => (((cont _ _).continuousOn.integrableOn_compact
    dc).const_mul _)]
  simp_rw [integral_const_mul]
  have val (B : Finset ℕ) : ∫ z in dom n, Complex.exp ((z.1/r1*((B.card:ℝ)-n):ℝ)*Complex.I)*
      Complex.exp ((z.2/r2*(∑ i ∈ B, site n i - ∑ i ∈ range n, site n i - n):ℝ)*Complex.I) =
      if B.card = n ∧ ∑ i ∈ B, i = n+stair n then ((2*π*r1)*(2*π*r2):ℝ) else 0 := by
    change ∫ z in Set.Icc (-(π*r1)) (π*r1) ×ˢ Set.Icc (-(π*r2)) (π*r2), _ ∂(volume.prod volume) = _
    rw [setIntegral_prod_mul (fun t : ℝ => Complex.exp ((t/r1*((B.card:ℝ)-n):ℝ)*Complex.I))
      (fun u : ℝ => Complex.exp ((u/r2*(∑ i ∈ B, site n i - ∑ i ∈ range n, site n i - n):ℝ)*Complex.I))]
    have w1 := wave r0 ((B.card:ℤ)-n)
    have e1 : ∀ t : ℝ, t/r1*((B.card:ℝ)-n) = t*((((B.card:ℤ)-n:ℤ):ℝ)/r1) := fun t => by push_cast; ring
    simp_rw [e1]
    rw [w1]
    by_cases c : B.card = n
    · rw [if_pos (by omega)]
      have w2 := wave r20 ((∑ i ∈ B, i : ℕ)-(n+stair n : ℕ))
      have e2 : ∀ u : ℝ, u/r2*(∑ i ∈ B, site n i - ∑ i ∈ range n, site n i - n) =
          u*((((∑ i ∈ B, i : ℕ)-(n+stair n : ℕ):ℤ):ℝ)/r2) := fun u => by
        have : ∑ i ∈ B, site n i - ∑ i ∈ range n, site n i - n = ((∑ i ∈ B, i : ℕ):ℝ)-(n+stair n : ℕ) := by
          rw [site_sum]
          unfold site
          rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,c]
          push_cast; simp only [nsmul_eq_mul]; ring
        rw [this]; push_cast; ring
      simp_rw [e2]
      rw [w2]
      by_cases d : ∑ i ∈ B, i = n+stair n
      · rw [if_pos (by omega),if_pos ⟨c,d⟩]; push_cast; ring
      · rw [if_neg (by omega),if_neg fun h => d h.2,Complex.ofReal_zero,mul_zero]
    · rw [if_neg (by omega),if_neg fun h => c h.1,Complex.ofReal_zero,zero_mul]
  simp_rw [val]
  rw [mul_sum,← sum_subset (s₁:=beads n n) (fun B hB => mem_powerset.mpr (beads_sub hB))]
  · refine sum_congr rfl fun B hB => ?_
    rw [if_pos (mem_beads.mp hB),hK B hB]; push_cast; ring
  · intro B _ hB
    rw [if_neg fun h => hB (mem_beads.mpr h),Complex.ofReal_zero,mul_zero]

end SignLaws.Fix
