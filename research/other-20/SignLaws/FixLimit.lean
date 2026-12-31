import SignLaws.FixWeight
import SignLaws.ShapeCumulants

/-!
# The scaled values

If the scaled power sums of odd index converge to the moments of the limit shape and those
of even index stay bounded, then the scaled value on an odd cycle converges to a free
cumulant, and the scaled value on an even cycle is close to a linear function.
-/
noncomputable section
open Finset Filter Topology
namespace SignLaws.Fix
open SignLaws.Long
open scoped Nat

/-- The coefficients of `G^(-k)`, where `G` is the Cauchy transform of the limit shape. -/
def gm (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => -(1/((n:ℝ)+1) * ∑ i : Fin (n+1), ((i.val:ℝ)+1)*k*Shape.mom (i.val+1) * gm k (n-i.val))
termination_by n => n
decreasing_by omega

theorem gm_succ (k n : ℕ) : gm k (n+1) =
    -(1/((n:ℝ)+1) * ∑ i ∈ range (n+1), ((i:ℝ)+1)*k*Shape.mom (i+1) * gm k (n-i)) := by
  rw [gm,← Fin.sum_univ_eq_sum_range (fun i => ((i:ℝ)+1)*k*Shape.mom (i+1) * gm k (n-i))]

theorem mom_odd {j : ℕ} (hj : Odd j) : Shape.mom j = 0 := by
  rcases Nat.lt_or_ge j 2 with h|h
  · obtain rfl : j = 1 := by obtain ⟨a,rfl⟩ := hj; omega
    unfold Shape.mom; simp
  · rw [Shape.mom_eq h,Shape.moment_odd hj]; simp

theorem gm_odd (k : ℕ) {n : ℕ} (hn : Odd n) : gm k n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact absurd hn (by decide)
    | succ n =>
      rw [gm_succ,sum_eq_zero,mul_zero,neg_zero]
      intro i hi
      have hi := mem_range.mp hi
      rcases Nat.even_or_odd i with e|o
      · rw [mom_odd e.add_one]; ring
      · rw [ih (n-i) (by omega) (by
          rw [Nat.odd_iff] at *; omega),mul_zero]

/-- The linear function for a cycle of length `k`. -/
def lf (k n : ℕ) (s : ℕ → ℝ) : ℝ := ∑ l ∈ range n, if Even l ∧ l ≠ 0 then gm k (n-1-l)*s l else 0

/-- The recursion for the linear function. -/
theorem lf_rec (k n : ℕ) (hn : Even n) (s : ℕ → ℝ) :
    ((n:ℝ)+1)*(-(k*lf k (n+1) s)) = -∑ i ∈ range (n+1), (((i:ℝ)+1)*k*Shape.mom (i+1)*(-(k*lf k (n-i) s)) +
      if Even i ∧ i ≠ 0 then ((i:ℝ)+1)*k*s i*gm k (n-i) else 0) := by
  have rec (m : ℕ) : ∑ i ∈ range m, ((i:ℝ)+1)*k*Shape.mom (i+1)*gm k (m-1-i) = -(m*gm k m) := by
    cases m with
    | zero => simp
    | succ m =>
      rw [gm_succ,Nat.add_sub_cancel]
      push_cast
      field_simp
  have swap : ∑ i ∈ range (n+1), ((i:ℝ)+1)*k*Shape.mom (i+1)*lf k (n-i) s =
      ∑ l ∈ range (n+1), if Even l ∧ l ≠ 0 then s l*(-(((n-l:ℕ):ℝ)*gm k (n-l))) else 0 := by
    unfold lf
    simp_rw [mul_sum]
    rw [sum_comm' (s':=fun l => range (n-l)) (t':=range (n+1)) (by
      intro i l; simp only [mem_range]; omega)]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with c
    · rw [← rec (n-l),mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show n-i-1-l = n-l-1-i by omega]; ring
    · simp
  rw [sum_add_distrib]
  have e1 : ∑ i ∈ range (n+1), ((i:ℝ)+1)*k*Shape.mom (i+1)*(-(k*lf k (n-i) s)) =
      -(k*∑ i ∈ range (n+1), ((i:ℝ)+1)*k*Shape.mom (i+1)*lf k (n-i) s) := by
    rw [mul_sum,← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e1,swap]
  unfold lf
  rw [mul_sum,mul_neg,mul_sum,mul_sum,← sum_neg_distrib,← sum_neg_distrib,← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.mp hl
  rw [Nat.add_sub_cancel]
  split_ifs
  · rw [Nat.cast_sub (by omega)]; ring
  · ring

/-! ### Convergence -/

section Limit
variable {α : Type*} {F : Filter α} {p : α → ℕ → ℝ} {N : α → ℝ} {L : ℕ} {K : ℝ}

/-- The scaling assumptions for the power sums up to the index `L`. -/
structure Good (F : Filter α) (p : α → ℕ → ℝ) (N : α → ℝ) (L : ℕ) (K : ℝ) : Prop where
  big : Tendsto N F atTop
  odd : ∀ l, l ≤ L → Odd l → Tendsto (fun a => p a l/N a^(2*l+2)) F (𝓝 (Shape.mom (l+1)))
  even : ∀ l, l ≤ L → Even l → l ≠ 0 → ∀ᶠ a in F, |p a l/N a^(2*l+1)| ≤ K

theorem Good.pos (g : Good F p N L K) : ∀ᶠ a in F, 1 ≤ N a := g.big.eventually_ge_atTop 1

theorem Good.inv (g : Good F p N L K) : Tendsto (fun a => (N a)⁻¹) F (𝓝 0) :=
  tendsto_inv_atTop_zero.comp g.big

/-- A bounded function times a small one. -/
theorem small_mul {f h : α → ℝ} {C : ℝ} (hf : Tendsto f F (𝓝 0)) (hh : ∀ᶠ a in F, |h a| ≤ C) :
    Tendsto (fun a => f a*h a) F (𝓝 0) := by
  have l := hf.abs.mul_const C
  rw [abs_zero,zero_mul] at l
  refine squeeze_zero_norm' ?_ l
  filter_upwards [hh] with a ha
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem Good.crude (g : Good F p N L K) {l : ℕ} (hl : l ≤ L) (h0 : l ≠ 0) {m : ℕ} (hm : 2*l+2 < m) :
    Tendsto (fun a => p a l/N a^m) F (𝓝 0) := by
  rcases Nat.even_or_odd l with e|o
  · have a : Tendsto (fun a => ((N a)⁻¹)^(m-(2*l+1))) F (𝓝 0) := by
      have := g.inv.pow (m-(2*l+1))
      rwa [zero_pow (by omega)] at this
    refine (small_mul a (g.even l hl e h0)).congr' ?_
    filter_upwards [g.pos] with a ha
    have : N a ≠ 0 := by linarith
    have s : N a^m = N a^(m-(2*l+1))*N a^(2*l+1) := by rw [← pow_add]; congr 1; omega
    rw [s,inv_pow]; field_simp
  · have a : Tendsto (fun a => ((N a)⁻¹)^(m-(2*l+2))) F (𝓝 0) := by
      have := g.inv.pow (m-(2*l+2))
      rwa [zero_pow (by omega)] at this
    have t := a.mul (g.odd l hl o)
    rw [zero_mul] at t
    refine t.congr' ?_
    filter_upwards [g.pos] with a ha
    have : N a ≠ 0 := by linarith
    have s : N a^m = N a^(m-(2*l+2))*N a^(2*l+2) := by rw [← pow_add]; congr 1; omega
    rw [s,inv_pow]; field_simp

/-- The value of a polynomial at the power sums. -/
abbrev ev (p : ℕ → ℝ) (f : R) : ℝ := MvPolynomial.aeval p f

theorem ev_C (p : ℕ → ℝ) (c : ℚ) : ev p (MvPolynomial.C c) = c := by
  simp [ev]

theorem qp_ev (p : ℕ → ℝ) (k i : ℕ) (hi : i ≠ 0) : ev p (qp k (i+1)) =
    ((i:ℝ)+1)*k*p i + ∑ l ∈ Ico 1 i, ((i+1).choose l:ℝ)*(k:ℝ)^(i+1-l)*p l := by
  unfold qp ev
  rw [map_sum,sum_Ico_succ_top (by omega),add_comm]
  congr 1
  · rw [map_mul,MvPolynomial.aeval_X]
    have := ev_C p (((i+1).choose i:ℚ)*(k:ℚ)^(i+1-i))
    unfold ev at this
    rw [this,Nat.choose_succ_self_right,show i+1-i = 1 by omega]
    push_cast; ring
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul,MvPolynomial.aeval_X]
    have := ev_C p (((i+1).choose l:ℚ)*(k:ℚ)^(i+1-l))
    unfold ev at this
    rw [this]; push_cast; ring

theorem cp_ev (p : ℕ → ℝ) (k n : ℕ) : ev p (cp k (n+1)) =
    -(1/((n:ℝ)+1) * ∑ i ∈ range (n+1), ev p (qp k (i+1))*ev p (cp k (n-i))) := by
  rw [cp_succ]
  unfold ev
  rw [map_neg,map_mul,map_sum]
  have := ev_C p (1/((n:ℚ)+1))
  unfold ev at this
  rw [this]
  simp only [map_mul]; push_cast; rfl

theorem qp_odd (g : Good F p N L K) (k : ℕ) {i : ℕ} (hi : Odd i) (hL : i ≤ L) :
    Tendsto (fun a => ev (p a) (qp k (i+1))/N a^(2*(i+1))) F (𝓝 (((i:ℝ)+1)*k*Shape.mom (i+1))) := by
  have i0 : i ≠ 0 := by rintro rfl; exact absurd hi (by decide)
  have t := ((g.odd i hL hi).const_mul (((i:ℝ)+1)*k)).add
    (tendsto_finset_sum (Ico 1 i) fun l hl => (g.crude (l:=l) (by have := mem_Ico.mp hl; omega)
      (by have := mem_Ico.mp hl; omega) (m:=2*(i+1)) (by have := mem_Ico.mp hl; omega)).const_mul
        (((i+1).choose l:ℝ)*(k:ℝ)^(i+1-l)))
  simp only [mul_zero,sum_const_zero,add_zero] at t
  refine t.congr fun a => ?_
  rw [qp_ev _ _ _ i0,add_div,sum_div]
  congr 1
  · rw [show 2*(i+1) = 2*i+2 by ring]; ring
  · exact sum_congr rfl fun l _ => by ring

theorem qp_even (g : Good F p N L K) (k : ℕ) {i : ℕ} (i0 : i ≠ 0) (hL : i ≤ L) :
    Tendsto (fun a => ev (p a) (qp k (i+1))/N a^(2*i+1) - ((i:ℝ)+1)*k*(p a i/N a^(2*i+1))) F (𝓝 0) := by
  have t := (tendsto_finset_sum (Ico 1 i) fun l hl => (g.crude (l:=l) (by have := mem_Ico.mp hl; omega)
      (by have := mem_Ico.mp hl; omega) (m:=2*i+1) (by have := mem_Ico.mp hl; omega)).const_mul
        (((i+1).choose l:ℝ)*(k:ℝ)^(i+1-l)))
  simp only [mul_zero,sum_const_zero] at t
  refine t.congr fun a => ?_
  rw [qp_ev _ _ _ i0,add_div,sum_div]
  have : ∑ l ∈ Ico 1 i, ((i+1).choose l:ℝ)*(k:ℝ)^(i+1-l)*p a l/N a^(2*i+1) =
      ∑ l ∈ Ico 1 i, ((i+1).choose l:ℝ)*(k:ℝ)^(i+1-l)*(p a l/N a^(2*i+1)) :=
    sum_congr rfl fun l _ => by ring
  rw [this]; ring

theorem lf_bound (g : Good F p N L K) (k n : ℕ) (hn : n ≤ L+1) : ∃ C : ℝ, ∀ᶠ a in F,
    |lf k n fun l => p a l/N a^(2*l+1)| ≤ C := by
  refine ⟨∑ l ∈ range n, if Even l ∧ l ≠ 0 then |gm k (n-1-l)| * K else 0,?_⟩
  have h : ∀ᶠ a in F, ∀ l ∈ range n, Even l ∧ l ≠ 0 → |p a l/N a^(2*l+1)| ≤ K := by
    rw [eventually_all_finset]
    intro l hl
    by_cases c : Even l ∧ l ≠ 0
    · filter_upwards [g.even l (by have := mem_range.mp hl; omega) c.1 c.2] with a ha _ using ha
    · exact Eventually.of_forall fun a h => absurd h c
  filter_upwards [h] with a ha
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  split_ifs with c
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha l hl c) (abs_nonneg _)
  · simp

/-- The coefficients of the generating function after scaling. -/
theorem cp_limit (g : Good F p N L K) (k n : ℕ) (hn : n ≤ L+1) :
    (Even n → Tendsto (fun a => ev (p a) (cp k n)/N a^(2*n)) F (𝓝 (gm k n))) ∧
    (Odd n → Tendsto (fun a => ev (p a) (cp k n)/N a^(2*n-1) +
      k*lf k n fun l => p a l/N a^(2*l+1)) F (𝓝 0)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => ?_,fun h => absurd h (by decide)⟩
      simp only [cp,gm,ev,map_one,mul_zero,pow_zero,div_one]
      exact tendsto_const_nhds
    | succ n =>
      -- odd coefficients are small in the coarse scale
      have co (j : ℕ) (hj : j < n+1) (o : Odd j) :
          Tendsto (fun a => ev (p a) (cp k j)/N a^(2*j)) F (𝓝 0) := by
        obtain ⟨C,hC⟩ := lf_bound g k j (by omega)
        have a := ((ih j hj (by omega)).2 o).mul g.inv
        rw [zero_mul] at a
        have b := (small_mul g.inv hC).const_mul (k:ℝ)
        rw [mul_zero] at b
        have c := a.sub b
        rw [sub_zero] at c
        refine c.congr' ?_
        filter_upwards [g.pos] with a ha
        have : N a ≠ 0 := by linarith
        have s : N a^(2*j) = N a^(2*j-1)*N a := by rw [← pow_succ]; congr 1; obtain ⟨b,rfl⟩ := o; omega
        rw [s,div_mul_eq_div_div,div_eq_mul_inv _ (N a)]; ring
      constructor
      · intro hE
        have hO : Odd n := by rw [Nat.odd_iff]; rw [Nat.even_iff] at hE; omega
        have term : ∀ i ∈ range (n+1), Tendsto (fun a => (ev (p a) (qp k (i+1))/N a^(2*(i+1)))*
            (ev (p a) (cp k (n-i))/N a^(2*(n-i)))) F (𝓝 (((i:ℝ)+1)*k*Shape.mom (i+1)*gm k (n-i))) := by
          intro i hi
          have hi := mem_range.mp hi
          rcases Nat.even_or_odd i with e|o
          · have oj : Odd (n-i) := by rw [Nat.odd_iff] at *; rw [Nat.even_iff] at e; omega
            rw [mom_odd e.add_one,mul_zero,zero_mul]
            by_cases i0 : i = 0
            · subst i0
              refine tendsto_const_nhds.congr fun a => ?_
              simp [ev,qp]
            · have q := (qp_even g k i0 (by omega))
              have q1 : Tendsto (fun a => ev (p a) (qp k (i+1))/N a^(2*(i+1))) F (𝓝 0) := by
                have a := q.mul g.inv
                rw [zero_mul] at a
                have b := (small_mul g.inv (g.even i (by omega) e i0)).const_mul (((i:ℝ)+1)*k)
                rw [mul_zero] at b
                have c := a.add b
                rw [add_zero] at c
                refine c.congr' ?_
                filter_upwards [g.pos] with a ha
                rw [show 2*(i+1) = 2*i+1+1 by ring,pow_succ _ (2*i+1),div_mul_eq_div_div,
                  div_eq_mul_inv _ (N a)]; ring
              have := q1.mul (co (n-i) (by omega) oj)
              rwa [zero_mul] at this
          · have ej : Even (n-i) := by rw [Nat.odd_iff] at *; rw [Nat.even_iff]; omega
            exact (qp_odd g k o (by omega)).mul ((ih (n-i) (by omega) (by omega)).1 ej)
        have t := ((tendsto_finset_sum _ term).const_mul (1/((n:ℝ)+1))).neg
        rw [← gm_succ] at t
        refine t.congr fun a => ?_
        rw [cp_ev,neg_div,mul_div_assoc,sum_div]
        congr 2
        refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.mp hi
        rw [show 2*(n+1) = 2*(i+1)+2*(n-i) by omega,pow_add,mul_div_mul_comm]
      · intro hO
        have hE : Even n := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hO; omega
        have term : ∀ i ∈ range (n+1), Tendsto (fun a =>
            ev (p a) (qp k (i+1))*ev (p a) (cp k (n-i))/N a^(2*n+1) -
            (((i:ℝ)+1)*k*Shape.mom (i+1)*(-(k*lf k (n-i) fun l => p a l/N a^(2*l+1))) +
              if Even i ∧ i ≠ 0 then ((i:ℝ)+1)*k*(p a i/N a^(2*i+1))*gm k (n-i) else 0)) F (𝓝 0) := by
          intro i hi
          have hi := mem_range.mp hi
          rcases Nat.even_or_odd i with e|o
          · have ej : Even (n-i) := by rw [Nat.even_iff] at *; omega
            rw [mom_odd e.add_one]
            by_cases i0 : i = 0
            · subst i0
              refine tendsto_const_nhds.congr fun a => ?_
              simp [ev,qp]
            · have c := (ih (n-i) (by omega) (by omega)).1 ej
              have q := (qp_even g k i0 (by omega)).mul c
              rw [zero_mul] at q
              have c' : Tendsto (fun a => ev (p a) (cp k (n-i))/N a^(2*(n-i)) - gm k (n-i)) F (𝓝 0) := by
                have := c.sub_const (gm k (n-i)); rwa [sub_self] at this
              have r := (small_mul c' (g.even i (by omega) e i0)).const_mul (((i:ℝ)+1)*k)
              rw [mul_zero] at r
              have s := q.add r
              rw [add_zero] at s
              refine s.congr fun a => ?_
              rw [if_pos ⟨e,i0⟩,show 2*n+1 = (2*i+1)+2*(n-i) by omega,pow_add _ (2*i+1) (2*(n-i)),mul_div_mul_comm]
              ring
          · have oj : Odd (n-i) := by rw [Nat.odd_iff] at *; rw [Nat.even_iff] at hE; omega
            have no : ¬ (Even i ∧ i ≠ 0) := fun h => (Nat.not_even_iff_odd.mpr o) h.1
            simp only [if_neg no,add_zero]
            have q := qp_odd g k o (by omega)
            obtain ⟨C,hC⟩ := lf_bound g k (n-i) (by omega)
            have c := (ih (n-i) (by omega) (by omega)).2 oj
            have r := q.mul c
            rw [mul_zero] at r
            have q' : Tendsto (fun a => ev (p a) (qp k (i+1))/N a^(2*(i+1)) - ((i:ℝ)+1)*k*Shape.mom (i+1)) F (𝓝 0) := by
              have := q.sub_const (((i:ℝ)+1)*k*Shape.mom (i+1)); rwa [sub_self] at this
            have t := (small_mul q' hC).const_mul (k:ℝ)
            rw [mul_zero] at t
            have s := r.sub t
            rw [sub_zero] at s
            refine s.congr fun a => ?_
            have x : 2*n+1 = 2*(i+1)+(2*(n-i)-1) := by obtain ⟨b,hb⟩ := oj; omega
            rw [x,pow_add,mul_div_mul_comm]
            ring
        have t := ((tendsto_finset_sum _ term).const_mul (1/((n:ℝ)+1))).neg
        simp only [sum_const_zero,mul_zero,neg_zero] at t
        refine t.congr fun a => ?_
        rw [sum_sub_distrib,cp_ev,show 2*(n+1)-1 = 2*n+1 by omega]
        have R := lf_rec k n hE fun l => p a l/N a^(2*l+1)
        have R' : ∑ i ∈ range (n+1), (((i:ℝ)+1)*k*Shape.mom (i+1)*(-(k*lf k (n-i) fun l => p a l/N a^(2*l+1))) +
              if Even i ∧ i ≠ 0 then ((i:ℝ)+1)*k*(p a i/N a^(2*i+1))*gm k (n-i) else 0) =
            ((n:ℝ)+1)*(k*lf k (n+1) fun l => p a l/N a^(2*l+1)) := by linarith
        rw [R',← sum_div]
        have n0 : (n:ℝ)+1 ≠ 0 := by positivity
        rw [neg_div,mul_div_assoc]
        generalize (∑ i ∈ range (n+1), ev (p a) (qp k (i+1))*ev (p a) (cp k (n-i)))/N a^(2*n+1) = S
        field_simp; ring

theorem W_ev (p : ℕ → ℝ) (k : ℕ) : ev p (W k 0) = -(1/(k:ℝ) *
    (ev p (cp k (k+1)) + ∑ u ∈ Ico 1 (k+2), (bb k u:ℝ)*ev p (cp k (k+1-u)))) := by
  unfold W ev
  have h (c : ℚ) := ev_C p c
  unfold ev at h
  rw [map_neg,map_mul,h,map_sum,range_eq_Ico,sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [map_mul,h,bb_zero,add_zero,Nat.sub_zero]
  push_cast
  rw [one_mul]

theorem cp_coarse (g : Good F p N L K) (k n : ℕ) (hn : n ≤ L+1) {m : ℕ} (hm : 2*n < m) :
    Tendsto (fun a => ev (p a) (cp k n)/N a^m) F (𝓝 0) := by
  have two : ∃ C : ℝ, ∀ᶠ a in F, |ev (p a) (cp k n)/N a^(2*n)| ≤ C := by
    rcases Nat.even_or_odd n with e|o
    · have := ((cp_limit g k n hn).1 e).abs
      exact ⟨_,(this.eventually_le_const (lt_add_one _))⟩
    · obtain ⟨C,hC⟩ := lf_bound g k n hn
      have := ((cp_limit g k n hn).2 o).abs
      rw [abs_zero] at this
      refine ⟨1+k*C,?_⟩
      filter_upwards [hC,this.eventually_le_const one_pos,g.pos] with a h1 h2 h3
      have s : N a^(2*n) = N a^(2*n-1)*N a := by rw [← pow_succ]; congr 1; obtain ⟨b,rfl⟩ := o; omega
      rw [s,div_mul_eq_div_div,abs_div,abs_of_pos (by linarith : 0 < N a)]
      refine (div_le_self (abs_nonneg _) h3).trans ?_
      have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
      have e : ev (p a) (cp k n)/N a^(2*n-1) = (ev (p a) (cp k n)/N a^(2*n-1) +
        k*lf k n fun l => p a l/N a^(2*l+1)) - k*lf k n fun l => p a l/N a^(2*l+1) := by ring
      rw [e]
      refine (abs_sub _ _).trans (add_le_add h2 ?_)
      rw [abs_mul,abs_of_nonneg k0]; exact mul_le_mul_of_nonneg_left h1 k0
  obtain ⟨C,hC⟩ := two
  have a : Tendsto (fun a => ((N a)⁻¹)^(m-2*n)) F (𝓝 0) := by
    have := g.inv.pow (m-2*n)
    rwa [zero_pow (by omega)] at this
  refine (small_mul a hC).congr' ?_
  filter_upwards [g.pos] with a ha
  have : N a ≠ 0 := by linarith
  have s : N a^m = N a^(m-2*n)*N a^(2*n) := by rw [← pow_add]; congr 1; omega
  rw [s,inv_pow]; field_simp

/-- One odd cycle. -/
theorem W_odd (g : Good F p N L K) {k : ℕ} (hk : Odd k) (hL : k ≤ L) :
    Tendsto (fun a => ev (p a) (W k 0)/N a^(2*k+2)) F (𝓝 (-(1/(k:ℝ)*gm k (k+1)))) := by
  have m := (cp_limit g k (k+1) (by omega)).1 hk.add_one
  have r := tendsto_finset_sum (Ico 1 (k+2)) fun u hu => (cp_coarse g k (k+1-u)
    (by omega) (m:=2*k+2) (by have := mem_Ico.mp hu; omega)).const_mul (bb k u:ℝ)
  simp only [mul_zero,sum_const_zero] at r
  have t := ((m.add r).const_mul (1/(k:ℝ))).neg
  rw [add_zero] at t
  refine t.congr fun a => ?_
  rw [W_ev,neg_div,mul_div_assoc,add_div,sum_div]
  congr 3
  exact sum_congr rfl fun u _ => by ring

/-- One even cycle. -/
theorem W_even (g : Good F p N L K) {k : ℕ} (hk : Even k) (k0 : 0 < k) (hL : k ≤ L) :
    Tendsto (fun a => ev (p a) (W k 0)/N a^(2*k+1) - lf k (k+1) fun l => p a l/N a^(2*l+1)) F (𝓝 0) := by
  have m := (cp_limit g k (k+1) (by omega)).2 hk.add_one
  have r := tendsto_finset_sum (Ico 1 (k+2)) fun u hu => (cp_coarse g k (k+1-u)
    (by omega) (m:=2*k+1) (by have := mem_Ico.mp hu; omega)).const_mul (bb k u:ℝ)
  simp only [mul_zero,sum_const_zero] at r
  have t := ((m.add r).const_mul (1/(k:ℝ))).neg
  rw [add_zero,mul_zero,neg_zero] at t
  refine t.congr fun a => ?_
  have c : ∑ u ∈ Ico 1 (k+2), (bb k u:ℝ)*(ev (p a) (cp k (k+1-u))/N a^(2*k+1)) =
      (∑ u ∈ Ico 1 (k+2), (bb k u:ℝ)*ev (p a) (cp k (k+1-u)))/N a^(2*k+1) := by
    rw [sum_div]; exact sum_congr rfl fun u _ => by ring
  have kn : (k:ℝ) ≠ 0 := by positivity
  rw [W_ev,neg_div,mul_div_assoc,add_div,c,show 2*(k+1)-1 = 2*k+1 by omega]
  generalize (∑ u ∈ Ico 1 (k+2), (bb k u:ℝ)*ev (p a) (cp k (k+1-u)))/N a^(2*k+1) = S
  generalize ev (p a) (cp k (k+1))/N a^(2*k+1) = T
  field_simp; ring

end Limit

/-! ### The free cumulants -/

open Polynomial in
theorem coeff_pow_rec (P : ℝ[X]) (m n : ℕ) : ((n:ℝ)+1)*((P^(m+1)).coeff (n+1)) =
    ((m:ℝ)+1)*∑ i ∈ range (n+1), ((i:ℝ)+1)*P.coeff (i+1)*(P^m).coeff (n-i) := by
  have h := congrArg (fun q => q.coeff n) (Polynomial.derivative_pow P (m+1))
  beta_reduce at h
  rw [Polynomial.coeff_derivative,Nat.add_sub_cancel,mul_assoc,Polynomial.coeff_C_mul,
    mul_comm (P^m),Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [mul_comm,h]
  push_cast
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_derivative]; ring

theorem momPoly_coeff (k j : ℕ) (h0 : j ≠ 0) (hj : j ≤ k) : (Shape.momPoly k).coeff j = Shape.mom j := by
  unfold Shape.momPoly
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · have : j = 1 := by
      by_contra q; exact h (mem_Icc.mpr ⟨by omega,hj⟩)
    rw [this,mom_odd odd_one]

theorem momPoly_pow (k : ℕ) {m n : ℕ} (h : n < m) : ((Shape.momPoly k)^m).coeff n = 0 := by
  have d : Polynomial.X ∣ Shape.momPoly k := by
    unfold Shape.momPoly
    refine dvd_sum fun j hj => ?_
    have := mem_Icc.mp hj
    exact (dvd_pow_self _ (by omega)).mul_left _
  exact Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd d m) n h

theorem gm_series (k n : ℕ) (hn : n ≤ k+1) (M : ℕ) (hM : n < M) :
    ∑ m ∈ range M, (-(k:ℝ))^m/m.factorial*((Shape.momPoly (k+1))^m).coeff n = gm k n := by
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    obtain ⟨M,rfl⟩ : ∃ M', M = M'+1 := ⟨M-1,by omega⟩
    cases n with
    | zero =>
      rw [sum_range_succ',sum_eq_zero]
      · simp [gm]
      · intro m _; rw [momPoly_pow _ (by omega),mul_zero]
    | succ n =>
      rw [sum_range_succ']
      simp only [pow_zero]
      have z : (1 : Polynomial ℝ).coeff (n+1) = 0 := by rw [Polynomial.coeff_one]; simp
      rw [z,mul_zero,add_zero,gm_succ]
      have n0 : (n:ℝ)+1 ≠ 0 := by positivity
      have key : ((n:ℝ)+1)*∑ m ∈ range M, (-(k:ℝ))^(m+1)/(m+1).factorial*((Shape.momPoly (k+1))^(m+1)).coeff (n+1) =
          -∑ i ∈ range (n+1), ((i:ℝ)+1)*k*Shape.mom (i+1)*gm k (n-i) := by
        rw [mul_sum]
        have t (m : ℕ) : ((n:ℝ)+1)*((-(k:ℝ))^(m+1)/(m+1).factorial*((Shape.momPoly (k+1))^(m+1)).coeff (n+1)) =
            ∑ i ∈ range (n+1), -(((i:ℝ)+1)*k*Shape.mom (i+1)*((-(k:ℝ))^m/m.factorial*((Shape.momPoly (k+1))^m).coeff (n-i))) := by
          rw [mul_left_comm,coeff_pow_rec,Nat.factorial_succ,mul_sum,mul_sum]
          refine sum_congr rfl fun i hi => ?_
          rw [momPoly_coeff _ _ (by omega) (by have := mem_range.mp hi; omega)]
          have : ((m.factorial:ℕ):ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
          push_cast
          field_simp; ring
        simp_rw [t]
        rw [sum_comm,← sum_neg_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.mp hi
        rw [sum_neg_distrib,← mul_sum,ih (n-i) (by omega) (by omega) M (by omega)]
      rw [← mul_neg,← key]; field_simp

theorem gm_cum {k : ℕ} : -(1/(k:ℝ)*gm k (k+1)) = Shape.cum (k+1) := by
  unfold Shape.cum
  rw [show ((k+1:ℕ):ℝ)-1 = k by push_cast; ring,gm_series k (k+1) le_rfl (k+1+1) (by omega)]
  ring

/-! ### Several cycles -/

section Several
variable {α : Type*} {F : Filter α} {p : α → ℕ → ℝ} {N : α → ℝ} {L : ℕ} {K : ℝ}

/-- The limiting factor of a cycle. -/
def fac (s : ℕ → ℝ) (k : ℕ) : ℝ := if Even k then lf k (k+1) s else Shape.cum (k+1)

theorem fac_bound (g : Good F p N L K) {k : ℕ} (hL : k ≤ L) : ∃ C : ℝ, ∀ᶠ a in F,
    |fac (fun l => p a l/N a^(2*l+1)) k| ≤ C := by
  unfold fac
  split_ifs
  · exact lf_bound g k (k+1) (by omega)
  · exact ⟨_,Eventually.of_forall fun _ => le_rfl⟩

theorem one_cycle (g : Good F p N L K) {k : ℕ} (k0 : 0 < k) (hL : k ≤ L) :
    Tendsto (fun a => ev (p a) (W k 0)/N a^(om (k+1)) - fac (fun l => p a l/N a^(2*l+1)) k) F (𝓝 0) := by
  unfold fac
  split_ifs with h
  · refine (W_even g h k0 hL).congr fun a => ?_
    have : om (k+1) = ((2*k+1:ℕ):ℤ) := by unfold om; rw [Nat.even_iff] at h; omega
    rw [this,zpow_natCast]
  · have o := Nat.not_even_iff_odd.mp h
    have := (W_odd g o hL).sub_const (Shape.cum (k+1))
    rw [gm_cum,sub_self] at this
    refine this.congr fun a => ?_
    have : om (k+1) = ((2*k+2:ℕ):ℤ) := by unfold om; rw [Nat.odd_iff] at o; omega
    rw [this,zpow_natCast]

theorem prod_bound (g : Good F p N L K) (ρ : List ℕ) (hL : ∀ k ∈ ρ, k ≤ L) : ∃ C : ℝ, ∀ᶠ a in F,
    |(ρ.map (fac fun l => p a l/N a^(2*l+1))).prod| ≤ C := by
  induction ρ with
  | nil => exact ⟨1,by simp⟩
  | cons k ρ ih =>
    obtain ⟨C,hC⟩ := ih fun k hk => hL k (List.mem_cons_of_mem _ hk)
    obtain ⟨D,hD⟩ := fac_bound g (hL k List.mem_cons_self)
    refine ⟨D*C,?_⟩
    filter_upwards [hC,hD] with a h1 h2
    rw [List.map_cons,List.prod_cons,abs_mul]
    exact mul_le_mul h2 h1 (abs_nonneg _) ((abs_nonneg _).trans h2)

theorem single_limit (g : Good F p N L K) (ρ : List ℕ) (h0 : ∀ k ∈ ρ, 0 < k) (hL : ∀ k ∈ ρ, k ≤ L) :
    Tendsto (fun a => ev (p a) (single ρ)/N a^(wr ρ) -
      (ρ.map (fac fun l => p a l/N a^(2*l+1))).prod) F (𝓝 0) := by
  induction ρ with
  | nil => simpa [single,wr,ev] using tendsto_const_nhds
  | cons k ρ ih =>
    have ih := ih (fun k hk => h0 k (List.mem_cons_of_mem _ hk)) fun k hk => hL k (List.mem_cons_of_mem _ hk)
    have o := one_cycle g (h0 k List.mem_cons_self) (hL k List.mem_cons_self)
    obtain ⟨C,hC⟩ := prod_bound g ρ fun k hk => hL k (List.mem_cons_of_mem _ hk)
    obtain ⟨D,hD⟩ := fac_bound g (hL k List.mem_cons_self)
    have t := ((o.mul ih).add (small_mul o hC)).add (small_mul ih hD)
    simp only [mul_zero,add_zero] at t
    refine t.congr' ?_
    filter_upwards [g.pos] with a ha
    have n0 : N a ≠ 0 := by linarith
    have e : ev (p a) (single (k::ρ)) = ev (p a) (W k 0)*ev (p a) (single ρ) := by
      simp [single,ev]
    have w : wr (k::ρ) = om (k+1) + wr ρ := by simp [wr]
    rw [e,w,zpow_add₀ n0,mul_div_mul_comm,List.map_cons,List.prod_cons]
    ring

/-- **The value on several cycles.** -/
theorem pol_limit (ρ : List ℕ) (h0 : ∀ k ∈ ρ, 0 < k) : ∃ L₀ : ℕ, ∀ (α : Type) (F : Filter α)
    (p : α → ℕ → ℝ) (N : α → ℝ) (L : ℕ) (K : ℝ), L₀ ≤ L → Good F p N L K → (∀ᶠ a in F, p a 0 = 0) →
    Tendsto (fun a => ev (p a) (pol ρ)/N a^(wr ρ) -
      (ρ.map (fac fun l => p a l/N a^(2*l+1))).prod) F (𝓝 0) := by
  classical
  set E := pol ρ - single ρ
  refine ⟨E.vars.sup id + ρ.sum,fun α F p N L K hL g hp => ?_⟩
  have kL : ∀ k ∈ ρ, k ≤ L := fun k hk => (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk).trans (by omega)
  have vL : ∀ l ∈ E.vars, l ≤ L := fun l hl => (le_sup (f:=id) hl).trans (by omega)
  have bd : ∃ K' : ℝ, 1 ≤ K' ∧ ∀ᶠ a in F, ∀ l ∈ range (L+1), |p a l| ≤ K'*N a^(wv l) := by
    refine ⟨|K|+1+∑ l ∈ range (L+1), |Shape.mom (l+1)|,by
      have : 0 ≤ ∑ l ∈ range (L+1), |Shape.mom (l+1)| := sum_nonneg fun _ _ => abs_nonneg _
      linarith [abs_nonneg K],?_⟩
    rw [eventually_all_finset]
    intro l hl
    have lL := mem_range.mp hl
    have s0 : |Shape.mom (l+1)| ≤ ∑ l ∈ range (L+1), |Shape.mom (l+1)| :=
      single_le_sum (f:=fun l => |Shape.mom (l+1)|) (fun _ _ => abs_nonneg _) hl
    rcases Nat.even_or_odd l with e|o
    · have w : wv l = ((2*l+1:ℕ):ℤ) := by unfold wv; rw [if_pos e]; push_cast; ring
      rw [w]
      by_cases l0 : l = 0
      · subst l0
        filter_upwards [g.pos,hp] with a ha hz
        rw [hz,abs_zero]; positivity
      · filter_upwards [g.pos,g.even l (by omega) e l0] with a ha hb
        have : 0 < N a^(2*l+1) := by positivity
        rw [abs_div,abs_of_pos this,div_le_iff₀ this] at hb
        rw [zpow_natCast]
        refine hb.trans (mul_le_mul_of_nonneg_right ?_ this.le)
        linarith [le_abs_self K,abs_nonneg (Shape.mom (l+1))]
    · have w : wv l = ((2*l+2:ℕ):ℤ) := by
        unfold wv; rw [if_neg (Nat.not_even_iff_odd.mpr o)]; push_cast; ring
      rw [w]
      filter_upwards [g.pos,(g.odd l (by omega) o).abs.eventually_le_const (lt_add_one _)] with a ha hb
      have : 0 < N a^(2*l+2) := by positivity
      rw [abs_div,abs_of_pos this,div_le_iff₀ this] at hb
      rw [zpow_natCast]
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ this.le)
      linarith [abs_nonneg K]
  obtain ⟨K',K1,hK⟩ := bd
  obtain ⟨C,C0,hC⟩ := (pol_wt ρ).bound K' K1
  have err : Tendsto (fun a => ev (p a) E/N a^(wr ρ)) F (𝓝 0) := by
    have l := (g.inv.pow 2).const_mul C
    rw [zero_pow two_ne_zero,mul_zero] at l
    refine squeeze_zero_norm' ?_ l
    filter_upwards [hK,g.pos] with a h1 h2
    have n0 : 0 < N a := by linarith
    have := hC (p a) (N a) h2 fun l hl => h1 l (mem_range.mpr (by have := vL l hl; omega))
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (zpow_pos n0 _),div_le_iff₀ (zpow_pos n0 _)]
    refine this.trans_eq ?_
    rw [zpow_sub₀ n0.ne']
    field_simp
    rfl
  have t := err.add (single_limit g ρ h0 kL)
  rw [add_zero] at t
  refine t.congr fun a => ?_
  have : ev (p a) (pol ρ) = ev (p a) E + ev (p a) (single ρ) := by
    unfold E ev; rw [map_sub]; ring
  rw [this,add_div]; ring

end Several

end SignLaws.Fix
