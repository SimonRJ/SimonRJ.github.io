import SignLaws.FixPoly
import Mathlib.Algebra.Polynomial.Eval.Defs
import SignLaws.LongIrr

/-!
# Several cycles: the main term and the weight of the rest

A power sum of odd index has the size `n^((l+1)/2)`, one of even index is smaller by `n^(1/4)`.
In these units the value on several cycles is the product of the values on the single
cycles, up to terms of smaller weight.
-/
noncomputable section
open Finset
namespace SignLaws.Fix
open SignLaws.Long
open scoped Nat

/-- The weight of a power sum, in quarters. -/
def wv (l : ℕ) : ℤ := 2*(l+1) - if Even l then 1 else 0

theorem wv_le (l : ℕ) : wv l ≤ 2*(l+1) := by unfold wv; split_ifs <;> omega
theorem wv_ge (l : ℕ) : 2*(l:ℤ)+1 ≤ wv l := by unfold wv; split_ifs <;> omega

/-- The weight of a monomial. -/
def wm (m : ℕ →₀ ℕ) : ℤ := m.sum fun l c => c * wv l

theorem wm_add (m n : ℕ →₀ ℕ) : wm (m+n) = wm m + wm n := by
  unfold wm
  rw [Finsupp.sum_add_index'] <;> intros <;> push_cast <;> ring

/-- All monomials have at most the weight `a`. -/
def Wt (a : ℤ) (f : R) : Prop := ∀ m ∈ f.support, wm m ≤ a

theorem Wt.mono {a b : ℤ} {f : R} (h : Wt a f) (hab : a ≤ b) : Wt b f := fun m hm => (h m hm).trans hab
theorem Wt.zero (a : ℤ) : Wt a 0 := fun m hm => by simp at hm
theorem Wt.add {a : ℤ} {f g : R} (hf : Wt a f) (hg : Wt a g) : Wt a (f+g) := fun m hm => by
  classical
  rcases mem_union.mp (MvPolynomial.support_add hm) with h|h
  exacts [hf m h,hg m h]
theorem Wt.mul {a b : ℤ} {f g : R} (hf : Wt a f) (hg : Wt b g) : Wt (a+b) (f*g) := fun m hm => by
  classical
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (MvPolynomial.support_mul f g hm)
  rw [wm_add]; exact add_le_add (hf x hx) (hg y hy)
theorem Wt.neg {a : ℤ} {f : R} (hf : Wt a f) : Wt a (-f) := fun m hm => by
  rw [MvPolynomial.support_neg] at hm; exact hf m hm
theorem Wt.sub {a : ℤ} {f g : R} (hf : Wt a f) (hg : Wt a g) : Wt a (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
theorem Wt.C (c : ℚ) : Wt 0 (MvPolynomial.C c) := fun m hm => by
  classical
  rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_C] at hm
  have : 0 = m := by by_contra h; rw [if_neg h] at hm; exact hm rfl
  subst this; simp [wm]
theorem Wt.X (l : ℕ) : Wt (wv l) (MvPolynomial.X l) := fun m hm => by
  classical
  rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_X'] at hm
  have : Finsupp.single l 1 = m := by by_contra h; rw [if_neg h] at hm; exact hm rfl
  subst this; simp [wm]
theorem Wt.cmul {a : ℤ} {f : R} (hf : Wt a f) (c : ℚ) : Wt a (MvPolynomial.C c*f) := by
  simpa using (Wt.C c).mul hf
theorem Wt.sum {ι : Type*} {a : ℤ} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, Wt a (f i)) :
    Wt a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Wt.zero a
  | insert _ _ hn ih =>
    rw [sum_insert hn]
    exact (h _ (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The weight of a term of degree `n`. -/
def om (n : ℕ) : ℤ := 2*n - (n%2 : ℕ)

theorem om_le (n : ℕ) : om n ≤ 2*n := by unfold om; omega

theorem qp_wt (k m : ℕ) : Wt (om m) (qp k m) := by
  refine Wt.sum _ _ fun l hl => ((Wt.X l).mono ?_).cmul _
  have := mem_Ico.mp hl
  unfold wv om
  split_ifs with h
  · omega
  · rcases Nat.lt_or_ge (l+1) m with g|g
    · omega
    · have := Nat.not_even_iff_odd.mp h
      obtain ⟨a,rfl⟩ := this
      omega

theorem cp_wt (k n : ℕ) : Wt (om n) (cp k n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [cp,← MvPolynomial.C_1]; exact Wt.C 1
    | succ n =>
      rw [cp_succ]
      refine (Wt.cmul (Wt.sum _ _ fun i hi => ?_) _).neg
      have hi := mem_range.mp hi
      refine ((qp_wt k (i+1)).mul (ih (n-i) (by omega))).mono ?_
      unfold om; omega

theorem W_wt (k m : ℕ) : Wt (2*(k+m+1)) (W k m) := by
  refine (Wt.cmul (Wt.sum _ _ fun u hu => Wt.cmul ((cp_wt k _).mono ?_) _) _).neg
  exact (om_le _).trans (by omega)

theorem W_main (k : ℕ) : Wt (om (k+1)) (W k 0) := by
  refine (Wt.cmul (Wt.sum _ _ fun u hu => Wt.cmul ((cp_wt k _).mono ?_) _) _).neg
  have := mem_range.mp hu
  unfold om; omega

/-! ### Moving one bead -/

/-- The change of a power sum when the bead at `x` moves down by `k`. -/
def dl (k l : ℕ) : Polynomial R := ∑ q ∈ range l,
  Polynomial.C (MvPolynomial.C ((l.choose q:ℚ)*(-(k:ℚ))^(l-q))) * Polynomial.X^q

/-- The substitution for a moved bead. -/
def mv (k : ℕ) : R →ₐ[ℚ] Polynomial R :=
  MvPolynomial.aeval fun l => Polynomial.C (MvPolynomial.X l) + dl k l

/-- Weights in the presence of the place of the bead. -/
def J (a : ℤ) (F : Polynomial R) : Prop := ∀ m : ℕ, Wt (a-2*m) (F.coeff m)

theorem J.mono {a b : ℤ} {F : Polynomial R} (h : J a F) (hab : a ≤ b) : J b F :=
  fun m => (h m).mono (by omega)
theorem J.add {a : ℤ} {F G : Polynomial R} (hF : J a F) (hG : J a G) : J a (F+G) := fun m => by
  rw [Polynomial.coeff_add]; exact (hF m).add (hG m)
theorem J.mul {a b : ℤ} {F G : Polynomial R} (hF : J a F) (hG : J b G) : J (a+b) (F*G) := fun m => by
  rw [Polynomial.coeff_mul]
  refine Wt.sum _ _ fun x hx => ((hF x.1).mul (hG x.2)).mono ?_
  have := mem_antidiagonal.mp hx
  omega
theorem J.zero (a : ℤ) : J a 0 := fun m => by rw [Polynomial.coeff_zero]; exact Wt.zero _
theorem J.C {a : ℤ} {f : R} (h : Wt a f) : J a (Polynomial.C f) := fun m => by
  rw [Polynomial.coeff_C]
  split_ifs with e
  · subst e; simpa using h
  · exact Wt.zero _
theorem J.sum {ι : Type*} {a : ℤ} (s : Finset ι) (f : ι → Polynomial R) (h : ∀ i ∈ s, J a (f i)) :
    J a (∑ i ∈ s, f i) := fun m => by
  rw [Polynomial.finset_sum_coeff]; exact Wt.sum _ _ fun i hi => h i hi m

theorem dl_J (k l : ℕ) : J (wv l-3) (dl k l) := by
  refine J.sum _ _ fun q hq m => ?_
  have hq := mem_range.mp hq
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  split_ifs with e
  · subst e; rw [mul_one]
    exact (Wt.C _).mono (by have := wv_ge l; omega)
  · rw [mul_zero]; exact Wt.zero _

theorem mv_mono (k : ℕ) (m : ℕ →₀ ℕ) : J (wm m-3)
    (mv k (MvPolynomial.monomial m 1) - Polynomial.C (MvPolynomial.monomial m 1)) := by
  have base (m : ℕ →₀ ℕ) : Wt (wm m) (MvPolynomial.monomial m (1:ℚ)) := fun x hx => by
    classical
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_monomial] at hx
    have : m = x := by by_contra h; rw [if_neg h] at hx; exact hx rfl
    rw [this]
  have comb (m n : ℕ →₀ ℕ)
      (hm : J (wm m-3) (mv k (MvPolynomial.monomial m 1) - Polynomial.C (MvPolynomial.monomial m 1)))
      (hn : J (wm n-3) (mv k (MvPolynomial.monomial n 1) - Polynomial.C (MvPolynomial.monomial n 1))) :
      J (wm (m+n)-3) (mv k (MvPolynomial.monomial (m+n) 1) -
        Polynomial.C (MvPolynomial.monomial (m+n) 1)) := by
    have e : MvPolynomial.monomial (m+n) (1:ℚ) = MvPolynomial.monomial m 1 * MvPolynomial.monomial n 1 := by
      rw [MvPolynomial.monomial_mul,one_mul]
    rw [e,map_mul,Polynomial.C_mul,wm_add]
    have s : mv k (MvPolynomial.monomial m 1) * mv k (MvPolynomial.monomial n 1) -
        Polynomial.C (MvPolynomial.monomial m 1) * Polynomial.C (MvPolynomial.monomial n 1) =
        (mv k (MvPolynomial.monomial m 1) - Polynomial.C (MvPolynomial.monomial m 1)) *
          (mv k (MvPolynomial.monomial n 1) - Polynomial.C (MvPolynomial.monomial n 1)) +
        ((mv k (MvPolynomial.monomial m 1) - Polynomial.C (MvPolynomial.monomial m 1)) *
          Polynomial.C (MvPolynomial.monomial n 1) +
        Polynomial.C (MvPolynomial.monomial m 1) *
          (mv k (MvPolynomial.monomial n 1) - Polynomial.C (MvPolynomial.monomial n 1))) := by ring
    rw [s]
    exact ((hm.mul hn).mono (by omega)).add (((hm.mul (J.C (base n))).mono (by omega)).add
      (((J.C (base m)).mul hn).mono (by omega)))
  have nil : J (wm 0-3) (mv k (MvPolynomial.monomial 0 1) - Polynomial.C (MvPolynomial.monomial 0 1)) := by
    have : MvPolynomial.monomial (0 : ℕ →₀ ℕ) (1:ℚ) = 1 := rfl
    rw [this,map_one,Polynomial.C_1,sub_self]; exact J.zero _
  induction m using Finsupp.induction_linear with
  | zero => exact nil
  | add m n hm hn => exact comb m n hm hn
  | single l c =>
    induction c with
    | zero => rw [Finsupp.single_zero]; exact nil
    | succ c ih =>
      rw [Finsupp.single_add]
      refine comb _ _ ih ?_
      have e : mv k (MvPolynomial.monomial (Finsupp.single l 1) 1) -
          Polynomial.C (MvPolynomial.monomial (Finsupp.single l 1) 1) = dl k l := by
        have : MvPolynomial.monomial (Finsupp.single l 1) (1:ℚ) = MvPolynomial.X l := rfl
        rw [this,mv,MvPolynomial.aeval_X]; ring
      rw [e]
      have : wm (Finsupp.single l 1) = wv l := by simp [wm]
      rw [this]; exact dl_J k l

theorem mv_wt (k : ℕ) {a : ℤ} {f : R} (h : Wt a f) : J (a-3) (mv k f - Polynomial.C f) := by
  have e : mv k f - Polynomial.C f = ∑ m ∈ f.support, Polynomial.C (MvPolynomial.C (f.coeff m)) *
      (mv k (MvPolynomial.monomial m 1) - Polynomial.C (MvPolynomial.monomial m 1)) := by
    have t (m : ℕ →₀ ℕ) (c : ℚ) : MvPolynomial.monomial m c = MvPolynomial.C c * MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.C_mul_monomial,mul_one]
    conv_lhs => rw [f.as_sum]
    rw [map_sum,map_sum,← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [t,map_mul,Polynomial.C_mul,mul_sub]
    congr 2
    exact (mv k).commutes _
  rw [e]
  refine J.sum _ _ fun m hm => ?_
  have := (J.C (Wt.C (f.coeff m))).mul (mv_mono k m)
  exact this.mono (by have := h m hm; omega)

/-- Sum over the beads. -/
def Tr (k : ℕ) (F : Polynomial R) : R := F.sum fun m a => a * W k m

theorem Tr_add (k : ℕ) (F G : Polynomial R) : Tr k (F+G) = Tr k F + Tr k G :=
  Polynomial.sum_add_index _ _ _ (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem Tr_C (k : ℕ) (f : R) : Tr k (Polynomial.C f) = f * W k 0 :=
  Polynomial.sum_C_index (zero_mul _)

theorem Tr_wt (k : ℕ) {a : ℤ} {F : Polynomial R} (h : J a F) : Wt (a+2*(k+1)) (Tr k F) :=
  Wt.sum _ _ fun m _ => ((h m).mul (W_wt k m)).mono (by omega)

/-- The polynomial for a cycle type. -/
def pol : List ℕ → R
  | [] => 1
  | k :: ρ => Tr k (mv k (pol ρ))

/-- The product of the polynomials of the single cycles. -/
def single (ρ : List ℕ) : R := (ρ.map fun k => W k 0).prod

/-- The weight of a cycle type. -/
def wr (ρ : List ℕ) : ℤ := (ρ.map fun k => om (k+1)).sum

theorem single_wt (ρ : List ℕ) : Wt (wr ρ) (single ρ) := by
  induction ρ with
  | nil => simpa [single,wr] using (Wt.C 1)
  | cons k ρ ih =>
    simp only [single,wr,List.map_cons,List.prod_cons,List.sum_cons]
    exact (W_main k).mul ih

/-- **Several cycles**: only the product of the single values matters. -/
theorem pol_wt (ρ : List ℕ) : Wt (wr ρ-2) (pol ρ - single ρ) := by
  induction ρ with
  | nil => simpa [pol,single] using Wt.zero _
  | cons k ρ ih =>
    have full : Wt (wr ρ) (pol ρ) := by
      have := (ih.mono (show wr ρ-2 ≤ wr ρ by omega)).add (single_wt ρ)
      rwa [sub_add_cancel] at this
    have e : pol (k::ρ) - single (k::ρ) =
        Tr k (mv k (pol ρ) - Polynomial.C (pol ρ)) + W k 0 * (pol ρ - single ρ) := by
      have : pol (k::ρ) = Tr k (mv k (pol ρ) - Polynomial.C (pol ρ)) + Tr k (Polynomial.C (pol ρ)) := by
        rw [← Tr_add,sub_add_cancel]; rfl
      rw [this,Tr_C]
      simp only [single,List.map_cons,List.prod_cons]; ring
    rw [e]
    have w : wr (k::ρ) = om (k+1) + wr ρ := by simp [wr]
    refine ((Tr_wt k (mv_wt k full)).mono ?_).add (((W_main k).mul ih).mono ?_)
    · rw [w]; unfold om; omega
    · rw [w]; omega

/-! ### The value -/

variable {r : ℕ}

theorem Tr_eval (e : Fin (r+1) → ℕ) (inj : Function.Injective e) {k : ℕ} (hk : 0 < k)
    (F : Polynomial R) : MvPolynomial.eval (pm e) (Tr k F) =
    ∑ i, term e k i * (F.map (MvPolynomial.eval (pm e))).eval (pl r (e i)) := by
  unfold Tr
  rw [Polynomial.sum_def,map_sum]
  simp_rw [map_mul,← residue e inj hk,Polynomial.eval_map,Polynomial.eval₂_eq_sum,Polynomial.sum_def,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun m _ => by ring

theorem pm_move (e : Fin (r+1) → ℕ) (k : ℕ) (x : Fin (r+1)) (h : k ≤ e x) (f : R) :
    MvPolynomial.eval (pm (Function.update e x (e x - k))) f =
      ((mv k f).map (MvPolynomial.eval (pm e))).eval (pl r (e x)) := by
  have hom : (MvPolynomial.eval (pm (Function.update e x (e x - k)))) =
      ((Polynomial.evalRingHom (pl r (e x))).comp
        (Polynomial.mapRingHom (MvPolynomial.eval (pm e)))).comp (mv k : R →+* Polynomial R) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [MvPolynomial.eval_C,RingHom.comp_apply,RingHom.coe_coe]
      have : mv k (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := (mv k).commutes c
      rw [this]; simp
    · intro l
      simp only [MvPolynomial.eval_X,RingHom.comp_apply,RingHom.coe_coe,mv,MvPolynomial.aeval_X,
        Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,Polynomial.map_add,Polynomial.map_C,
        Polynomial.eval_add,Polynomial.eval_C]
      have d : ((dl k l).map (MvPolynomial.eval (pm e))).eval (pl r (e x)) =
          (pl r (e x)-k)^l - pl r (e x)^l := by
        unfold dl
        rw [Polynomial.map_sum,Polynomial.eval_finset_sum,sub_eq_add_neg (pl r (e x)) (k:ℚ),add_pow,
          sum_range_succ]
        simp only [Nat.choose_self,Nat.sub_self,pow_zero,mul_one,Nat.cast_one,add_sub_cancel_right]
        refine sum_congr rfl fun q _ => ?_
        simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
          Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,MvPolynomial.eval_C]
        ring
      rw [d]
      unfold pm
      have s : ∑ i, pl r (Function.update e x (e x - k) i)^l =
          ∑ i, pl r (e i)^l + ((pl r (e x)-k)^l - pl r (e x)^l) := by
        rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase univ (fun i => pl r (e i)^l) (mem_univ x),
          Function.update_self,sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (ne_of_mem_erase hi)]]
        have : pl r (e x - k) = pl r (e x) - k := by unfold pl; push_cast [h]; ring
        rw [this]; ring
      rw [s]; ring
  exact RingHom.congr_fun hom f

theorem val_eq (ρ : List ℕ) (hρ : ∀ k ∈ ρ, 0 < k) (e : Fin (r+1) → ℕ) (inj : Function.Injective e) :
    val ρ e = MvPolynomial.eval (pm e) (pol ρ) := by
  classical
  induction ρ generalizing e with
  | nil => simp [val,pol]
  | cons k ρ ih =>
    rw [val,pol,Tr_eval e inj (hρ k List.mem_cons_self)]
    refine sum_congr rfl fun x _ => ?_
    by_cases c : k ≤ e x
    · rw [← pm_move e k x c]
      by_cases j : Function.Injective (Function.update e x (e x - k))
      · rw [ih (fun k hk => hρ k (List.mem_cons_of_mem _ hk)) _ j]
      · have : term e k x = 0 := by
          have := nor_update k e inj x c
          rw [Function.Injective] at j
          push_neg at j
          obtain ⟨p,q,pq,n⟩ := j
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
          unfold term
          rw [prod_eq_zero (mem_erase.mpr ⟨y1,mem_univ y⟩),mul_zero]
          rw [y2]; push_cast [c]; simp
        rw [this,zero_mul,zero_mul]
    · have : term e k x = 0 := by
        rw [term,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
      rw [this,zero_mul,zero_mul]

theorem prod_zp {ι : Type*} (s : Finset ι) (g : ι → ℤ) {N : ℝ} (hN : 0 < N) :
    ∏ i ∈ s, N^(g i) = N^(∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hn ih => rw [prod_insert hn,sum_insert hn,ih,zpow_add₀ hN.ne']

/-- The size of a polynomial. -/
theorem Wt.bound {a : ℤ} {f : R} (h : Wt a f) (K : ℝ) (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ → ℝ) (N : ℝ), 1 ≤ N → (∀ l ∈ f.vars, |p l| ≤ K*N^(wv l)) →
      |MvPolynomial.aeval p f| ≤ C*N^a := by
  refine ⟨∑ m ∈ f.support, |((f.coeff m : ℚ):ℝ)| * K^(m.sum fun _ c => c) + 1,by positivity,
    fun p N hN hp => ?_⟩
  have N0 : 0 < N := by linarith
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [add_mul,one_mul,sum_mul]
  have : 0 < N^a := by positivity
  refine le_add_of_le_of_nonneg (sum_le_sum fun m hm => ?_) this.le
  rw [abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_prod]
  calc ∏ i ∈ m.support, |p i^m i| ≤ ∏ i ∈ m.support, (K^(m i)*N^((m i:ℤ)*wv i)) := by
        refine prod_le_prod (fun _ _ => abs_nonneg _) fun i hi => ?_
        rw [abs_pow,mul_comm (m i:ℤ),zpow_mul,zpow_natCast,← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hp i ((MvPolynomial.mem_vars i).mpr ⟨m,hm,hi⟩)) _
    _ = K^(m.sum fun _ c => c)*N^(wm m) := by
        rw [prod_mul_distrib,prod_pow_eq_pow_sum]
        congr 1
        unfold wm Finsupp.sum
        exact prod_zp _ _ N0
    _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hN (h m hm)) (by positivity)

end SignLaws.Fix
