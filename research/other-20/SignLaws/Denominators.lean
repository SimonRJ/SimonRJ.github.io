import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries

/-!
# A bounded sum over the multiples of a real number

Let `‖x‖` be the distance of `x` to the nearest integer. For every `c > 0` the
sum of `1/(q² ‖qβ‖)` over all `q ≤ M` with `q‖qβ‖ ≥ c` is bounded by a constant
that depends neither on the real number `β` nor on `M`.
-/
noncomputable section
open Finset
open scoped Classical
namespace SignLaws.Denominators

def nd (x : ℝ) : ℝ := |x - round x|

theorem nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _
theorem nd_le (x : ℝ) (z : ℤ) : nd x ≤ |x - z| := round_le x z

theorem nd_sub (x y : ℝ) : nd (x - y) ≤ nd x + nd y := by
  refine (nd_le _ (round x - round y)).trans ?_
  have : x - y - ((round x - round y : ℤ):ℝ) = (x - round x) - (y - round y) := by push_cast; ring
  rw [this]
  exact abs_sub _ _

variable (β : ℝ)

theorem exists_small (i : ℕ) : ∃ r : ℕ, 0 < r ∧ r ≤ 8*2^i ∧ nd (r*β) ≤ 1/(8*2^i) := by
  obtain ⟨k,a,b,h⟩ := Real.exists_nat_abs_mul_sub_round_le β (n:=8*2^i) (by positivity)
  refine ⟨k,a,b,h.trans ?_⟩
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The least `r` with `‖rβ‖ ≤ 2^(-i)/8`. -/
def den (i : ℕ) : ℕ := Nat.find (p:=fun r => 0 < r ∧ nd (r*β) ≤ 1/(8*2^i))
  (let ⟨r,a,_,c⟩ := exists_small β i; ⟨r,a,c⟩)

theorem den_pos (i : ℕ) : 0 < den β i :=
  (Nat.find_spec (p:=fun r => 0 < r ∧ nd (r*β) ≤ 1/(8*2^i)) _).1

theorem den_small (i : ℕ) : nd (den β i*β) ≤ 1/(8*2^i) :=
  (Nat.find_spec (p:=fun r => 0 < r ∧ nd (r*β) ≤ 1/(8*2^i)) _).2

theorem den_min {i r : ℕ} (h : 0 < r) (h' : nd (r*β) ≤ 1/(8*2^i)) : den β i ≤ r :=
  Nat.find_min' _ ⟨h,h'⟩

theorem den_le (i : ℕ) : den β i ≤ 8*2^i := by
  obtain ⟨r,a,b,c⟩ := exists_small β i
  exact (den_min β a c).trans b

theorem den_mono (i : ℕ) : den β i ≤ den β (i+1) := by
  refine den_min β (den_pos β _) ((den_small β (i+1)).trans ?_)
  exact one_div_le_one_div_of_le (by positivity) (by rw [pow_succ]; nlinarith [pow_pos (two_pos (α:=ℝ)) i])

theorem den_grow (i : ℕ) (h : den β (i+1) < den β (i+2)) :
    den β i + den β (i+1) ≤ den β (i+2) := by
  have : den β i ≤ den β (i+2) - den β (i+1) := by
    refine den_min β (by omega) ?_
    rw [Nat.cast_sub h.le,sub_mul]
    refine (nd_sub _ _).trans ((add_le_add (den_small β (i+2)) (den_small β (i+1))).trans ?_)
    have : (0:ℝ) < 2^i := by positivity
    rw [pow_succ,pow_succ]
    rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  omega

/-- The sum of the reciprocals of the different denominators. -/
theorem den_sum (I : ℕ) : ∑ r ∈ (range I).image (den β), 1/(r:ℝ) ≤ 4 := by
  have pos (i : ℕ) : (0:ℝ) < den β i := by exact_mod_cast den_pos β i
  have one (i : ℕ) : 1/(den β i:ℝ) ≤ 1 := by
    rw [div_le_one (pos i)]; exact_mod_cast den_pos β i
  have key : ∀ I, ∑ r ∈ (range (I+2)).image (den β), 1/(r:ℝ) ≤
      4 - (1/(den β (I+1):ℝ) + 1/2*(1/(den β I:ℝ))) := by
    intro I
    induction I with
    | zero =>
      have : (range 2).image (den β) = {den β 0,den β 1} := by
        ext x; simp [range_succ,eq_comm,or_comm]
      rw [this]
      have a := one 0
      have b := one 1
      by_cases h : den β 0 = den β 1
      · rw [h,pair_eq_singleton,sum_singleton]; simp only [zero_add]; linarith
      · rw [sum_pair h]
        have g : (2:ℝ) ≤ den β 1 := by
          have u : den β 0 ≤ den β 1 := den_mono β 0
          have := den_pos β 0
          exact_mod_cast (show 2 ≤ den β 1 by omega)
        have : 1/(den β 1:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) g
        simp only [zero_add]; linarith
    | succ I ih =>
      rw [range_succ,image_insert]
      rcases (den_mono β (I+1)).eq_or_lt with h|h
      · rw [insert_eq_of_mem (mem_image.mpr ⟨I+1,mem_range.mpr (by omega),h⟩)]
        refine ih.trans ?_
        have : 1/(den β (I+1):ℝ) ≤ 1/(den β I:ℝ) :=
          one_div_le_one_div_of_le (pos I) (by exact_mod_cast den_mono β I)
        rw [← h]; linarith
      · refine (sum_insert_le _ _ (by positivity)).trans ?_
        have g : (den β I:ℝ) + den β (I+1) ≤ den β (I+2) := by exact_mod_cast den_grow β I h
        have a := pos I
        have b := pos (I+1)
        have c := pos (I+2)
        have : 2*(1/(den β (I+2):ℝ)) ≤ 1/2*(1/(den β (I+1):ℝ)) + 1/2*(1/(den β I:ℝ)) := by
          have e : 1/(den β (I+2):ℝ) ≤ 1/((den β I:ℝ)+den β (I+1)) :=
            one_div_le_one_div_of_le (by positivity) g
          have f : 2*(1/((den β I:ℝ)+den β (I+1))) ≤
              1/2*(1/(den β (I+1):ℝ)) + 1/2*(1/(den β I:ℝ)) := by
            rw [← sub_nonneg]
            have : 1/2*(1/(den β (I+1):ℝ)) + 1/2*(1/(den β I:ℝ)) -
                2*(1/((den β I:ℝ)+den β (I+1))) = ((den β I:ℝ)-den β (I+1))^2/
                  (2*(den β I*den β (I+1)*((den β I:ℝ)+den β (I+1)))) := by field_simp; ring
            rw [this]; positivity
          linarith
        have e : (I+1+1:ℕ) = I+2 := rfl
        rw [e]
        linarith
  rcases I with _|_|I
  · simp
  · simp only [zero_add,range_one,image_singleton,sum_singleton]; linarith [one 0]
  · refine (key I).trans ?_
    have := pos I
    have := pos (I+1)
    have : 0 ≤ 1/(den β (I+1):ℝ) + 1/2*(1/(den β I:ℝ)) := by positivity
    linarith
where
  sum_insert_le (s : Finset ℕ) (a : ℕ) (h : 0 ≤ 1/(a:ℝ)) :
      ∑ r ∈ insert a s, 1/(r:ℝ) ≤ 1/(a:ℝ) + ∑ r ∈ s, 1/(r:ℝ) := by
    by_cases ha : a ∈ s
    · rw [insert_eq_of_mem ha]; linarith
    · rw [sum_insert ha]

/-! ### Multiples of the denominators -/

theorem cube_tail {b₀ : ℕ} (h : 0 < b₀) (T : Finset ℕ) (hT : ∀ b ∈ T, b₀ ≤ b) :
    ∑ b ∈ T, 1/(b:ℝ)^3 ≤ 2/(b₀:ℝ)^2 := by
  have b0 : (0:ℝ) < b₀ := by exact_mod_cast h
  have sub : T ⊆ Ioo (b₀-1) (T.sup id+1) := by
    intro b hb
    have := le_sup (f:=id) hb
    have := hT b hb
    simp only [id] at *
    rw [mem_Ioo]; omega
  have e : ((b₀-1:ℕ):ℝ)+1 = b₀ := by
    rw [Nat.cast_sub h]; push_cast; ring
  have q := sum_Ioo_inv_sq_le (α:=ℝ) (b₀-1) (T.sup id+1)
  rw [e] at q
  calc _ ≤ ∑ b ∈ T, 1/(b₀:ℝ)*((b:ℝ)^2)⁻¹ := by
        refine sum_le_sum fun b hb => ?_
        have : (b₀:ℝ) ≤ b := by exact_mod_cast hT b hb
        have : 0 < (b:ℝ) := by linarith
        rw [← one_div,div_mul_div_comm,one_mul]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        rw [show (b:ℝ)^3 = b*b^2 by ring]
        gcongr
    _ ≤ 1/(b₀:ℝ)*(2/b₀) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ q) (by positivity)
        exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ = _ := by field_simp; ring

theorem inner_sum {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (T : Finset ℕ) (hT : 0 ∉ T) :
    ∑ b ∈ T, (if c ≤ (b:ℝ)^2*y then 1/((b:ℝ)^3*y) else 0) ≤ 2/c := by
  rw [← sum_filter]
  set U := T.filter fun b : ℕ => c ≤ (b:ℝ)^2*y with hU
  rcases U.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; positivity
  · set b₀ := U.min' h with hb
    have m := U.min'_mem h
    rw [← hb] at m
    obtain ⟨m1,m2⟩ := mem_filter.mp m
    have b0 : 0 < b₀ := Nat.pos_of_ne_zero fun q => hT (q ▸ m1)
    have b0' : (0:ℝ) < b₀ := by exact_mod_cast b0
    have y0 : 0 < y := by
      rcases hy.eq_or_lt with q|q
      · rw [← q,mul_zero] at m2; linarith
      · exact q
    have t := cube_tail b0 U fun b hb' => U.min'_le b hb'
    calc _ = 1/y*∑ b ∈ U, 1/(b:ℝ)^3 := by
          rw [mul_sum]
          exact sum_congr rfl fun b _ => by rw [div_mul_div_comm,one_mul,mul_comm]
      _ ≤ 1/y*(2/(b₀:ℝ)^2) := mul_le_mul_of_nonneg_left t (by positivity)
      _ = 2/((b₀:ℝ)^2*y) := by field_simp; ring
      _ ≤ 2/c := div_le_div_of_nonneg_left (by norm_num) hc m2

/-- The value of `‖brβ‖` for small multiples. -/
theorem nd_multiple {r b : ℕ} (h : b*nd (r*β) ≤ 1/4) : nd ((b*r:ℕ)*β) = b*nd (r*β) := by
  set ε := (r:ℝ)*β - round (r*β) with hε
  have e : nd (r*β) = |ε| := rfl
  rw [e] at h ⊢
  have x : ((b*r:ℕ):ℝ)*β - ((b*round (r*β) : ℤ):ℝ) = b*ε := by rw [hε]; push_cast; ring
  have s : |(b:ℝ)*ε| = b*|ε| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg b)]
  apply le_antisymm
  · refine (nd_le _ (b*round (r*β))).trans ?_
    rw [x,s]
  · by_cases q : round (((b*r:ℕ):ℝ)*β) = b*round (r*β)
    · unfold nd; rw [q,x,s]
    · have : (1:ℝ) ≤ |((round (((b*r:ℕ):ℝ)*β) - b*round (r*β) : ℤ):ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr q)
      have t : ((round (((b*r:ℕ):ℝ)*β) - b*round (r*β) : ℤ):ℝ) =
          (((b*r:ℕ):ℝ)*β - ((b*round (r*β) : ℤ):ℝ)) -
            (((b*r:ℕ):ℝ)*β - round (((b*r:ℕ):ℝ)*β)) := by push_cast; ring
      rw [t,x] at this
      have u := this.trans (abs_sub _ _)
      rw [s] at u
      change 1 ≤ b*|ε| + nd (((b*r:ℕ):ℝ)*β) at u
      linarith

def term (c : ℝ) (q : ℕ) : ℝ := if c ≤ q*nd (q*β) then 1/((q:ℝ)^2*nd (q*β)) else 0

theorem term_nonneg (c : ℝ) (q : ℕ) : 0 ≤ term β c q := by
  unfold term; split
  · have := nd_nonneg (q*β); positivity
  · exact le_rfl

theorem multiples {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∑ q ∈ (Icc 1 M).filter (fun q => den β (Nat.log2 q) ∣ q), term β c q ≤ 8/c := by
  set R := (range (M+1)).image (den β) with hR
  have step : ∑ q ∈ (Icc 1 M).filter (fun q => den β (Nat.log2 q) ∣ q), term β c q ≤
      ∑ r ∈ R, ∑ b ∈ Icc 1 M, 1/(r:ℝ)*
        (if c ≤ (b:ℝ)^2*(r*nd (r*β)) then 1/((b:ℝ)^3*(r*nd (r*β))) else 0) := by
    rw [← sum_product']
    refine sum_le_sum_of_injOn (fun q => (den β (Nat.log2 q),q/den β (Nat.log2 q))) ?_ ?_ ?_ ?_
    · rintro ⟨r,b⟩ _
      have := nd_nonneg (r*β)
      dsimp only
      split <;> positivity
    · intro q hq
      obtain ⟨a,d⟩ := mem_filter.mp hq
      obtain ⟨a1,a2⟩ := mem_Icc.mp a
      refine mem_product.mpr ⟨mem_image.mpr ⟨_,mem_range.mpr ?_,rfl⟩,mem_Icc.mpr ⟨?_,?_⟩⟩
      · have := (Nat.log2_lt (n:=q) (k:=q) (by omega)).mpr Nat.lt_two_pow_self; omega
      · exact Nat.div_pos (Nat.le_of_dvd a1 d) (den_pos β _)
      · exact (Nat.div_le_self _ _).trans a2
    · intro q hq q' hq' e
      obtain ⟨_,d⟩ := mem_filter.mp (mem_coe.mp hq)
      obtain ⟨_,d'⟩ := mem_filter.mp (mem_coe.mp hq')
      simp only [Prod.mk.injEq] at e
      rw [← Nat.div_mul_cancel d,← Nat.div_mul_cancel d',e.2,e.1]
    · intro q hq
      obtain ⟨a,d⟩ := mem_filter.mp hq
      obtain ⟨a1,_⟩ := mem_Icc.mp a
      obtain ⟨b,hb⟩ := d
      have rp := den_pos β (Nat.log2 q)
      have sm := den_small β (Nat.log2 q)
      generalize hr : den β (Nat.log2 q) = r at *
      have rr : (0:ℝ) < r := by exact_mod_cast rp
      have qb : q/r = b := by rw [hb]; exact Nat.mul_div_cancel_left _ rp
      dsimp only
      rw [hr,qb]
      have bp : (0:ℝ) < b := by
        rcases Nat.eq_zero_or_pos b with h|h
        · rw [h,mul_zero] at hb; omega
        · exact_mod_cast h
      have lt : (q:ℝ) < 2*2^(Nat.log2 q) := by
        have := Nat.lt_log2_self (n:=q)
        rw [pow_succ] at this
        exact_mod_cast (by omega : q < 2*2^(Nat.log2 q))
      have bq : (b:ℝ) ≤ q := by
        rw [hb]; push_cast
        have : (1:ℝ) ≤ r := by exact_mod_cast rp
        nlinarith
      have m : nd (q*β) = b*nd (r*β) := by
        have := nd_multiple β (r:=r) (b:=b) (by
          have p2 : (0:ℝ) < 2^(Nat.log2 q) := by positivity
          calc (b:ℝ)*nd (r*β) ≤ (2*2^(Nat.log2 q))*(1/(8*2^(Nat.log2 q))) :=
                mul_le_mul (bq.trans lt.le) sm (nd_nonneg _) (by positivity)
            _ = 1/4 := by field_simp; ring)
        rw [← this,hb,mul_comm r b]
      have qr : (q:ℝ) = r*b := by rw [hb]; push_cast; rfl
      unfold term
      rw [m,qr]
      have e : (r:ℝ)*b*(b*nd (r*β)) = b^2*(r*nd (r*β)) := by ring
      rw [e]
      split_ifs with h
      · refine le_of_eq ?_
        rw [div_mul_div_comm]; congr 1 <;> ring
      · rw [mul_zero]
  refine step.trans ?_
  have : ∀ r ∈ R, ∑ b ∈ Icc 1 M, 1/(r:ℝ)*
      (if c ≤ (b:ℝ)^2*(r*nd (r*β)) then 1/((b:ℝ)^3*(r*nd (r*β))) else 0) ≤ 1/(r:ℝ)*(2/c) := by
    intro r _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (inner_sum hc (mul_nonneg (Nat.cast_nonneg _) (nd_nonneg _)) _
      (by simp)) (by positivity)
  refine (sum_le_sum this).trans ?_
  rw [← sum_mul]
  calc _ ≤ 4*(2/c) := mul_le_mul_of_nonneg_right (den_sum β _) (by positivity)
    _ = _ := by ring
where
  sum_le_sum_of_injOn {s : Finset ℕ} {t : Finset (ℕ×ℕ)} {f : ℕ → ℝ} {g : ℕ×ℕ → ℝ}
      (e : ℕ → ℕ×ℕ) (h0 : ∀ x ∈ t, 0 ≤ g x) (h1 : ∀ q ∈ s, e q ∈ t)
      (h2 : Set.InjOn e s) (h3 : ∀ q ∈ s, f q ≤ g (e q)) : ∑ q ∈ s, f q ≤ ∑ x ∈ t, g x := by
    refine (sum_le_sum h3).trans ?_
    rw [← sum_image (f:=g) (g:=e) h2]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr h1) fun x hx _ => h0 x hx

/-! ### The other integers -/

theorem coprime_round {r : ℕ} (rp : 0 < r) {i : ℕ} (hr : r = den β i) :
    IsCoprime (round (r*β)) (r:ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra h
  set d := Int.gcd (round (r*β)) r with hd
  have d0 : d ≠ 0 := by
    intro q
    rw [hd,Int.gcd_eq_zero_iff] at q
    have := q.2
    omega
  obtain ⟨u,hu⟩ : (d:ℤ) ∣ round (r*β) := Int.gcd_dvd_left
  obtain ⟨w,hw⟩ : d ∣ r := by
    have : (d:ℤ) ∣ r := Int.gcd_dvd_right
    exact_mod_cast this
  have w0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with q|q
    · rw [q,mul_zero] at hw; omega
    · exact q
  have dR : (2:ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  have : nd (w*β) ≤ 1/(8*2^i) := by
    refine (nd_le _ u).trans ?_
    have e : (r:ℝ)*β - round (r*β) = d*(w*β-u) := by
      rw [hu]; nth_rewrite 1 [hw]; push_cast; ring
    have s := den_small β i
    rw [← hr] at s
    unfold nd at s
    rw [e,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ d by linarith)] at s
    nlinarith [abs_nonneg (w*β-u)]
  have := den_min β w0 this
  rw [← hr] at this
  have : d*w ≤ w := by omega
  have : d ≤ 1 := by
    by_contra q
    nlinarith
  omega

theorem block (i : ℕ) :
    ∑ q ∈ (Ico (2^i) (2^(i+1))).filter (fun q => ¬ den β i ∣ q), 1/((q:ℝ)^2*nd (q*β)) ≤
      70*((i+4:ℝ)/2^i) := by
  obtain ⟨r,hr⟩ : ∃ r, r = den β i := ⟨_,rfl⟩
  have rp : 0 < r := hr ▸ den_pos β i
  have rl : r ≤ 8*2^i := hr ▸ den_le β i
  have cop := coprime_round β rp hr
  have sm : nd (r*β) ≤ 1/(8*2^i) := hr ▸ den_small β i
  rw [← hr]
  set j := round ((r:ℝ)*β) with hj
  have rr : (0:ℝ) < r := by exact_mod_cast rp
  have Q0 : (0:ℝ) < 2^i := by positivity
  let s (q : ℕ) : ℕ := ((q*j) % (r:ℤ)).toNat
  let F (x : ℕ) : ℝ := 1/(x:ℝ) + 1/((r:ℝ)-x)
  have rz : (0:ℤ) < r := by exact_mod_cast rp
  have sv (q : ℕ) : ((s q:ℕ):ℤ) = (q*j) % (r:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ rz.ne')
  have sr (q : ℕ) : s q < r := by
    have := Int.emod_lt_of_pos (q*j) rz
    have := sv q
    omega
  have spos (q : ℕ) (h : ¬ r ∣ q) : 0 < s q := by
    by_contra c
    have c' : s q = 0 := by omega
    have := sv q
    rw [c'] at this
    have d : (r:ℤ) ∣ q*j := Int.dvd_of_emod_eq_zero this.symm
    have := cop.symm.dvd_of_dvd_mul_right d
    exact h (by exact_mod_cast this)
  have each : ∀ q ∈ (Ico (2^i) (2^(i+1))).filter (fun q => ¬ r ∣ q),
      1/((q:ℝ)^2*nd (q*β)) ≤ 2*r/(2^i)^2*F (s q) := by
    intro q hq
    obtain ⟨a,h⟩ := mem_filter.mp hq
    obtain ⟨a1,a2⟩ := mem_Ico.mp a
    have x0 := spos q h
    have x1 := sr q
    set x := s q with hx
    have X0 : (0:ℝ) < x := by exact_mod_cast x0
    have X1 : (0:ℝ) < (r:ℝ)-x := by have : (x:ℝ) < r := by exact_mod_cast x1
                                    linarith
    have q1 : (2:ℝ)^i ≤ q := by exact_mod_cast a1
    have q2 : (q:ℝ) ≤ 2*2^i := by
      have : q ≤ 2*2^i := by rw [pow_succ] at a2; omega
      exact_mod_cast this
    -- the distance to an integer
    have far : ∀ z : ℤ, min (x:ℝ) (r-x) ≤ |((q*j-z*r : ℤ):ℝ)| := by
      intro z
      have e : (q*j-z*r:ℤ) = x + r*((q*j)/(r:ℤ)-z) := by
        have := Int.emod_add_ediv (q*j) (r:ℤ)
        rw [hx,sv]; linarith
      rw [e]
      generalize ((q*j)/(r:ℤ)-z) = y
      push_cast
      rcases le_or_lt 0 y with hy|hy
      · refine (min_le_left _ _).trans ?_
        have : (0:ℝ) ≤ y := by exact_mod_cast hy
        have : 0 ≤ (r:ℝ)*y := by positivity
        rw [abs_of_nonneg (by linarith)]; linarith
      · refine (min_le_right _ _).trans ?_
        have : (y:ℝ) ≤ -1 := by exact_mod_cast (by omega : y ≤ -1)
        have : (r:ℝ)*y ≤ r*(-1) := mul_le_mul_of_nonneg_left this rr.le
        refine le_trans ?_ (neg_le_abs _)
        linarith
    have m1 : 1 ≤ min (x:ℝ) (r-x) := by
      refine le_min (by exact_mod_cast x0) ?_
      have : (x:ℝ)+1 ≤ r := by exact_mod_cast x1
      linarith
    have low : min (x:ℝ) (r-x)/(2*r) ≤ nd (q*β) := by
      unfold nd
      set z := round ((q:ℝ)*β)
      have e : (q:ℝ)*β - z = (((q*j-z*r : ℤ):ℝ) + q*(r*β-j))/r := by
        push_cast; field_simp; ring
      rw [e,abs_div,abs_of_pos rr,div_le_div_iff₀ (by positivity) rr]
      have f := far z
      have g : |(q:ℝ)*(r*β-j)| ≤ 1/4 := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
        calc (q:ℝ)*|r*β-j| ≤ (2*2^i)*(1/(8*2^i)) :=
              mul_le_mul q2 sm (abs_nonneg _) (by positivity)
          _ = 1/4 := by field_simp; ring
      have t : |((q*j-z*r : ℤ):ℝ)| - |(q:ℝ)*(r*β-j)| ≤ |((q*j-z*r : ℤ):ℝ) + q*(r*β-j)| := by
        have := abs_sub_abs_le_abs_sub ((q*j-z*r : ℤ):ℝ) (-(q*(r*β-j)))
        rwa [abs_neg,sub_neg_eq_add] at this
      have : min (x:ℝ) (r-x)/2 ≤ |((q*j-z*r : ℤ):ℝ) + q*(r*β-j)| := by linarith
      nlinarith
    have m0 : 0 < min (x:ℝ) (r-x) := by linarith
    have inv : 1/min (x:ℝ) (r-x) ≤ F x := by
      simp only [F]
      rcases min_cases (x:ℝ) (r-x) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h]
      · have : 0 < 1/((r:ℝ)-x) := by positivity
        linarith
      · have : 0 < 1/(x:ℝ) := by positivity
        linarith
    calc 1/((q:ℝ)^2*nd (q*β)) ≤ 1/((2^i)^2*(min (x:ℝ) (r-x)/(2*r))) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          gcongr
      _ = 2*r/(2^i)^2*(1/min (x:ℝ) (r-x)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left inv (by positivity)
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  -- sum over the residues
  have maps : ∀ q ∈ (Ico (2^i) (2^(i+1))).filter (fun q => ¬ r ∣ q), s q ∈ Ico 1 r := by
    intro q hq
    exact mem_Ico.mpr ⟨spos q (mem_filter.mp hq).2,sr q⟩
  have F0 (x : ℕ) (hx : x ∈ Ico 1 r) : 0 ≤ F x := by
    have : (x:ℝ) < r := by exact_mod_cast (mem_Ico.mp hx).2
    have : 0 < (r:ℝ)-x := by linarith
    simp only [F]; positivity
  have fiber (x : ℕ) : (#{q ∈ (Ico (2^i) (2^(i+1))).filter (fun q => ¬ r ∣ q) | s q = x}:ℝ) ≤
      2^i/r + 2 := by
    have c : #{q ∈ (Ico (2^i) (2^(i+1))).filter (fun q => ¬ r ∣ q) | s q = x} ≤
        #(Icc (2^i/r) (2^(i+1)/r)) := by
      refine card_le_card_of_injOn (fun q => q/r) (fun q hq => ?_) fun q hq q' hq' e => ?_
      · obtain ⟨a,_⟩ := mem_filter.mp (mem_coe.mp hq)
        obtain ⟨a,_⟩ := mem_filter.mp a
        obtain ⟨a1,a2⟩ := mem_Ico.mp a
        exact mem_coe.mpr (mem_Icc.mpr ⟨Nat.div_le_div_right a1,Nat.div_le_div_right a2.le⟩)
      · have h1 := (mem_filter.mp (mem_coe.mp hq)).2
        have h2 := (mem_filter.mp (mem_coe.mp hq')).2
        have h3 : (q*j) % (r:ℤ) = (q'*j) % (r:ℤ) := by rw [← sv,← sv,h1,h2]
        have h4 : (r:ℤ) ∣ ((q:ℤ)-q')*j := by
          rw [sub_mul]; exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod,h3]; simp)
        have h5 : (r:ℤ) ∣ (q:ℤ)-q' := cop.symm.dvd_of_dvd_mul_right h4
        have h6 : q % r = q' % r := by
          have : (q:ℤ) % r = q' % r := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
            (Int.emod_eq_zero_of_dvd h5)
          exact_mod_cast this
        simp only at e
        rw [← Nat.div_add_mod q r,← Nat.div_add_mod q' r,e,h6]
    have c1 : ((2^(i+1)/r:ℕ):ℝ) ≤ 2*2^i/r := by
      refine Nat.cast_div_le.trans (le_of_eq ?_)
      push_cast; rw [pow_succ]; ring
    have c2 : (2^i:ℝ)/r - 1 ≤ ((2^i/r:ℕ):ℝ) := by
      have := Nat.lt_div_mul_add (a:=2^i) rp
      have : (2^i:ℝ) < ((2^i/r:ℕ):ℝ)*r + r := by exact_mod_cast this
      rw [sub_le_iff_le_add,div_le_iff₀ rr]; linarith
    have le : 2^i/r ≤ 2^(i+1)/r := Nat.div_le_div_right (Nat.pow_le_pow_right (by norm_num) (by omega))
    have c3 : (#(Icc (2^i/r) (2^(i+1)/r)):ℝ) = ((2^(i+1)/r:ℕ):ℝ) + 1 - ((2^i/r:ℕ):ℝ) := by
      rw [Nat.card_Icc,Nat.cast_sub (by omega)]; push_cast; ring
    have : (#{q ∈ (Ico (2^i) (2^(i+1))).filter (fun q => ¬ r ∣ q) | s q = x}:ℝ) ≤
        #(Icc (2^i/r) (2^(i+1)/r)) := by exact_mod_cast c
    have e : 2*2^i/(r:ℝ) = 2^i/r+2^i/r := by ring
    rw [c3] at this; linarith
  have total : ∑ x ∈ Ico 1 r, F x ≤ 2*(1+Real.log r) := by
    have h1 : ∑ x ∈ Ico 1 r, 1/(x:ℝ) ≤ 1+Real.log r := by
      have h := harmonic_le_one_add_log r
      rw [harmonic_eq_sum_Icc] at h
      push_cast at h
      refine le_trans ?_ h
      simp only [one_div]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
        rw [mem_Ico] at hx; rw [mem_Icc]; omega) fun _ _ _ => by positivity
    have h2 : ∑ x ∈ Ico 1 r, 1/((r:ℝ)-x) = ∑ x ∈ Ico 1 r, 1/(x:ℝ) := by
      refine sum_bij' (fun x _ => r-x) (fun x _ => r-x) ?_ ?_ ?_ ?_ ?_
      all_goals intro x hx; rw [mem_Ico] at hx
      · exact mem_Ico.mpr ⟨Nat.sub_pos_of_lt hx.2,Nat.sub_lt (by omega) hx.1⟩
      · exact mem_Ico.mpr ⟨Nat.sub_pos_of_lt hx.2,Nat.sub_lt (by omega) hx.1⟩
      · exact Nat.sub_sub_self hx.2.le
      · exact Nat.sub_sub_self hx.2.le
      · rw [Nat.cast_sub hx.2.le]
    simp only [F]
    rw [sum_add_distrib,h2]; linarith
  have sumF : ∑ q ∈ (Ico (2^i) (2^(i+1))).filter (fun q => ¬ r ∣ q), F (s q) ≤
      (2^i/r+2)*(2*(1+Real.log r)) := by
    rw [← sum_fiberwise_of_maps_to maps]
    calc _ ≤ ∑ x ∈ Ico 1 r, (2^i/r+2)*F x := by
          refine sum_le_sum fun x hx => ?_
          rw [sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2],sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (fiber x) (F0 x hx)
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left total (by positivity)
  have lg : 1+Real.log r ≤ i+4 := by
    have a : Real.log r ≤ Real.log (8*2^i) := Real.log_le_log rr (by exact_mod_cast rl)
    have b : Real.log (8*2^i) = (i+3)*Real.log 2 := by
      rw [show (8:ℝ)*2^i = 2^(i+3) by rw [pow_add]; ring,Real.log_pow]; push_cast; ring
    have c : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have d : (i+3:ℝ)*Real.log 2 ≤ (i+3)*1 := mul_le_mul_of_nonneg_left c (by positivity)
    linarith
  have lg0 : 0 ≤ 1+Real.log r := by
    have := Real.log_nonneg (show (1:ℝ) ≤ r by exact_mod_cast rp); linarith
  have rl' : (r:ℝ) ≤ 8*2^i := by exact_mod_cast rl
  calc _ ≤ 2*r/(2^i)^2*((2^i/r+2)*(2*(1+Real.log r))) :=
        mul_le_mul_of_nonneg_left sumF (by positivity)
    _ = 4*(2^i+2*r)*(1+Real.log r)/(2^i)^2 := by field_simp; ring
    _ ≤ 4*(2^i+2*(8*2^i))*(i+4)/(2^i)^2 := by gcongr
    _ = 68*((i+4:ℝ)/2^i) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem powers (I : ℕ) : ∑ i ∈ range I, (i+4:ℝ)/2^i ≤ 10 := by
  have : ∑ i ∈ range I, (i+4:ℝ)/2^i = 10 - (2*I+10)/2^I := by
    induction I with
    | zero => simp
    | succ I ih =>
      rw [sum_range_succ,ih,pow_succ]
      have : (0:ℝ) < 2^I := by positivity
      push_cast; field_simp; ring
  rw [this]
  have : 0 ≤ (2*I+10:ℝ)/2^I := by positivity
  linarith

/-- **Bounded denominators.** -/
theorem total {c : ℝ} (hc : 0 < c) (M : ℕ) : ∑ q ∈ Icc 1 M, term β c q ≤ 8/c + 700 := by
  rw [← sum_filter_add_sum_filter_not _ (fun q => den β (Nat.log2 q) ∣ q)]
  refine add_le_add (multiples β hc M) ?_
  have maps : ∀ q ∈ (Icc 1 M).filter (fun q => ¬ den β (Nat.log2 q) ∣ q),
      Nat.log2 q ∈ range (M+1) := by
    intro q hq
    have := mem_Icc.mp (mem_filter.mp hq).1
    have := (Nat.log2_lt (n:=q) (k:=q) (by omega)).mpr Nat.lt_two_pow_self
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to maps]
  have each (i : ℕ) : ∑ q ∈ (Icc 1 M).filter (fun q => ¬ den β (Nat.log2 q) ∣ q) with
      Nat.log2 q = i, term β c q ≤ 70*((i+4:ℝ)/2^i) := by
    refine le_trans ?_ (block β i)
    refine (sum_le_sum (g:=fun q : ℕ => 1/((q:ℝ)^2*nd (q*β))) fun q _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => ?_)
    · unfold term; split
      · exact le_rfl
      · have := nd_nonneg (q*β); positivity
    · intro q hq
      obtain ⟨a,b⟩ := mem_filter.mp hq
      obtain ⟨a,d⟩ := mem_filter.mp a
      have q0 := (mem_Icc.mp a).1
      rw [b] at d
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,d⟩
      · rw [← b]; exact Nat.log2_self_le (by omega)
      · rw [← b]; exact Nat.lt_log2_self
    · have := nd_nonneg (q*β); positivity
  refine (sum_le_sum fun i _ => each i).trans ?_
  rw [← mul_sum]
  linarith [powers (M+1)]

end SignLaws.Denominators
