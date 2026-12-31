import SignLaws.MasterSeries

/-!
# One more part equal to one

The node of a last part equal to one is integrated out exactly. What remains is the
coefficient of its first power, which is the slope of the integrand at zero.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter

/-- A polynomial function with the given constant and linear coefficients. -/
def Jet (F : ℂ → ℂ) (a b : ℂ) : Prop :=
  ∃ p : Polynomial ℂ, (∀ v, F v = p.eval v) ∧ p.coeff 0 = a ∧ p.coeff 1 = b

namespace Jet
variable {F G : ℂ → ℂ} {a b a' b' : ℂ}

theorem mul (h : Jet F a b) (g : Jet G a' b') : Jet (fun v => F v * G v) (a*a') (a*b'+b*a') := by
  obtain ⟨p,hp,p0,p1⟩ := h
  obtain ⟨q,hq,q0,q1⟩ := g
  exact ⟨p*q,fun v => by rw [Polynomial.eval_mul,← hp,← hq],by rw [Polynomial.mul_coeff_zero,p0,q0],
    by rw [Polynomial.mul_coeff_one,p0,p1,q0,q1]⟩

theorem const (c : ℂ) : Jet (fun _ => c) c 0 :=
  ⟨Polynomial.C c,fun v => by simp,by simp,by simp [Polynomial.coeff_C]⟩

theorem line (a b : ℂ) : Jet (fun v => a + b*v) a b := by
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X,fun v => by simp,by simp,?_⟩
  simp [Polynomial.coeff_C]

theorem flat (a : ℂ) (k : ℕ) : Jet (fun v => a + v^(k+2)) a 0 := by
  refine ⟨Polynomial.C a + Polynomial.X^(k+2),fun v => by simp,by simp,?_⟩
  simp [Polynomial.coeff_C,Polynomial.coeff_X_pow]

theorem pow (h : Jet F a b) (m : ℕ) : Jet (fun v => F v ^ m) (a^m) (m*a^(m-1)*b) := by
  induction m with
  | zero => simpa using const 1
  | succ m ih =>
    have := ih.mul h
    simp only [← pow_succ] at this
    refine cast (congrArg (Jet _ _) ?_) this
    rw [Nat.add_sub_cancel]
    cases m with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; push_cast; ring

theorem ones {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {b : ι → ℂ}
    (h : ∀ i ∈ s, Jet (F i) 1 (b i)) : Jet (fun v => ∏ i ∈ s, F i v) 1 (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    have := h.1.mul (ih h.2)
    simp only [prod_insert hi,sum_insert hi]
    refine cast ?_ this
    congr 1
    · ring
    · ring

theorem flats {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, Jet (F i) (a i) 0) : Jet (fun v => ∏ i ∈ s, F i v) (∏ i ∈ s, a i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    have := h.1.mul (ih h.2)
    simp only [prod_insert hi]
    refine cast ?_ this
    congr 1
    ring

/-- An exact rule for one node finds the linear coefficient. -/
theorem integral {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} {V : Υ → Fin 1 → ℂˣ} {L : Υ → ℂ}
    (hv : CoreMoments ν V L) (h : Jet F a b) :
    (∫ x, L x * ((V x 0:ℂ)⁻¹ * F (V x 0)) ∂ν) = b := by
  obtain ⟨p,hp,_,p1⟩ := h
  have e (x : Υ) : L x * ((V x 0:ℂ)⁻¹ * F (V x 0)) =
      ∑ i ∈ range (p.natDegree+1), p.coeff i * (L x * ∏ j, (V x j:ℂ)^((fun _ => (i:ℤ)-1 : Fin 1 → ℤ) j)) := by
    rw [hp,Polynomial.eval_eq_sum_range,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_one,zpow_sub₀ (Units.ne_zero _),zpow_natCast,zpow_one]
    field_simp
    ring
  simp only [e]
  rw [integral_finset_sum _ (fun i _ => (hv.integrable _).const_mul _)]
  simp only [integral_const_mul,hv.integral]
  have z (i : ℕ) : ((fun _ => (i:ℤ)-1 : Fin 1 → ℤ) = 0) ↔ i = 1 := by
    constructor
    · intro h
      have := congrFun h 0
      simp only [Pi.zero_apply] at this
      omega
    · rintro rfl; funext _; simp
  simp only [z,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range]
  split
  · exact p1
  · rw [← p1]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
end Jet

variable {d N : ℕ}

/-- The full product of the power sums. -/
def sums (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) : ℂ :=
  ∏ k ∈ range n, (tracePower z (k+1) + tracePower w (k+1)) ^ f (k+1)

/-- The linear coefficient in the node of the last part. -/
def slope (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) : ℂ :=
  f 1 * (tracePower z 1 + tracePower w 1)^(f 1 - 1) *
    (∏ k ∈ range (n-1), (tracePower z (k+2) + tracePower w (k+2)) ^ f (k+2)) -
  ((∑ i, (z i:ℂ)⁻¹) + ∑ v, (w v:ℂ)⁻¹) * sums n f z w

theorem slope_laur (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) :
    Laur (fun w : Fin N → ℂˣ => slope n f z w) := by
  unfold slope sums
  refine Laur.sub (((Laur.const _).mul (((Laur.const _).add (.trace _)).pow _)).mul
    (.prod _ fun k _ => ((Laur.const _).add (.trace _)).pow _)) ?_
  exact ((Laur.const _).add (.sum _ fun v _ => .inv v)).mul
    (.prod _ fun k _ => ((Laur.const _).add (.trace _)).pow _)

theorem sums_laur (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) :
    Laur (fun w : Fin N → ℂˣ => sums n f z w) :=
  .prod _ fun k _ => ((Laur.const _).add (.trace _)).pow _

private theorem last_split (T : List ℕ) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    (w : Fin N → ℂˣ) (v : Fin 1 → ℂˣ) (hl : T.length = N) :
    rest (T++[1]) n f z (Fin.append w v) = targetProduct T w * weylProduct w * crossProduct z w *
      ((v 0:ℂ)⁻¹ * ((∏ i, (1 - (v 0:ℂ)/(z i:ℂ))) * (∏ i, (1 - (v 0:ℂ)/(w i:ℂ))) *
        ∏ k ∈ range n, (tracePower z (k+1) + tracePower w (k+1) + (v 0:ℂ)^(k+1)) ^ f (k+1))) := by
  have e1 : targetProduct [1] v = (v 0:ℂ)⁻¹ := by simp [targetProduct,Character.target]
  have e2 : weylProduct v = 1 := by simp [weylProduct]
  rw [rest,targetProduct_append _ _ _ _ hl,weylProduct_append,crossProduct_append,e1,e2]
  simp only [tracePower_append]
  have e3 (k : ℕ) : tracePower v k = (v 0:ℂ)^k := by simp [tracePower]
  have e4 (m : ℕ) (u : Fin m → ℂˣ) : crossProduct u v = ∏ i, (1 - (v 0:ℂ)/(u i:ℂ)) := by
    simp [crossProduct]
  simp only [e3,e4,add_assoc]
  ring

theorem slope_jet {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) :
    Jet (fun v => (∏ i, (1 - v/(z i:ℂ))) * (∏ i, (1 - v/(w i:ℂ))) *
      ∏ k ∈ range n, (tracePower z (k+1) + tracePower w (k+1) + v^(k+1)) ^ f (k+1))
      (sums n f z w) (slope n f z w) := by
  have one (m : ℕ) (u : Fin m → ℂˣ) : Jet (fun v => ∏ i, (1 - v/(u i:ℂ))) 1 (∑ i, -(u i:ℂ)⁻¹) := by
    refine Jet.ones _ fun i _ => ?_
    have := Jet.line 1 (-(u i:ℂ)⁻¹)
    refine cast (congrArg (Jet · 1 _) ?_) this
    funext v
    rw [div_eq_mul_inv]; ring
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let P (k : ℕ) := tracePower z k + tracePower w k
  have hi : Jet (fun v => ∏ k ∈ range m, (P (k+2) + v^(k+2))^f (k+2))
      (∏ k ∈ range m, P (k+2)^f (k+2)) 0 := by
    refine Jet.flats _ fun k _ => ?_
    have := (Jet.flat (P (k+2)) k).pow (f (k+2))
    rwa [mul_zero] at this
  have lo : Jet (fun v => (P 1 + v^1)^f 1) (P 1^f 1) (f 1 * P 1^(f 1-1)) := by
    have := (Jet.line (P 1) 1).pow (f 1)
    simpa only [one_mul,mul_one,pow_one] using this
  have := ((one d z).mul (one N w)).mul (hi.mul lo)
  simp only [Nat.succ_eq_add_one,prod_range_succ' _ m,zero_add,sums,slope,Nat.add_sub_cancel]
  refine cast ?_ this
  congr 1
  · rw [one_mul,one_mul]
  · simp only [sum_neg_distrib,P]; ring

section
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

/-- The inner integral for added parts with a last part one, as an integral over the
nodes of the other parts. -/
theorem inner_one {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} [SFinite ν]
    {T : List ℕ} (hl : T.length = N) {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ} (hw : CoreMoments ν W K) :
    inner (T++[1]) n f z = ∫ y, K y * (targetProduct T (W y) * weylProduct (W y) *
      (crossProduct z (W y) * slope n f z (W y))) ∂ν := by
  let V := coreNodes (d := 1) (fun _ => 1)
  have hv : CoreMoments (coreMeasure 1) V (fun _ => 1) := core_moments _
  have hj := join_rules hw hv
  have hl' : (T++[1]).length = N+1 := by rw [List.length_append,hl]; rfl
  rw [inner_rule' hl' n f z hj]
  have hi := rule_integrable (rest_laur (T++[1]) n f z) hj
  rw [integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change (∫ x, K y * 1 * rest (T++[1]) n f z (Fin.append (W y) (V x)) ∂coreMeasure 1) = _
  have e (x) : K y * 1 * rest (T++[1]) n f z (Fin.append (W y) (V x)) =
      (K y * (targetProduct T (W y) * weylProduct (W y) * crossProduct z (W y))) *
        (1 * ((V x 0:ℂ)⁻¹ * ((∏ i, (1 - (V x 0:ℂ)/(z i:ℂ))) * (∏ i, (1 - (V x 0:ℂ)/(W y i:ℂ))) *
        ∏ k ∈ range n, (tracePower z (k+1) + tracePower (W y) (k+1) + (V x 0:ℂ)^(k+1)) ^ f (k+1)))) := by
    rw [last_split T n f z _ _ hl]; ring
  simp only [e]
  rw [integral_const_mul,Jet.integral hv (slope_jet hn f z (W y))]
  ring
end

theorem inner_zero {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ}
    {T : List ℕ} (hl : T.length = N) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ} (hw : CoreMoments ν W K) :
    inner T n f z = ∫ y, K y * (targetProduct T (W y) * weylProduct (W y) *
      (crossProduct z (W y) * sums n f z (W y))) ∂ν := by
  rw [inner_rule' hl n f z hw]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [rest,sums]; ring

/-- The mean of the front factor over a set of permutations of the nodes. -/
def front (S : Finset (Equiv.Perm (Fin N))) (T : List ℕ) (w : Fin N → ℂˣ) : ℂ :=
  (S.card:ℂ)⁻¹ * ∑ σ ∈ S, targetProduct T (w ∘ σ) * weylProduct (w ∘ σ)

theorem front_laur (S : Finset (Equiv.Perm (Fin N))) (T : List ℕ) :
    Laur (fun w : Fin N → ℂˣ => front S T w) :=
  (Laur.const _).mul (.sum _ fun σ _ => ((Laur.target T).mul .weyl).compose σ)

theorem mean_front {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ}
    {S : Finset (Equiv.Perm (Fin N))} (hS : S.Nonempty) (T : List ℕ)
    {G : (Fin N → ℂˣ) → ℂ} (hG : Laur G) (sym : ∀ σ : Equiv.Perm (Fin N), ∀ w, G (w ∘ σ) = G w)
    {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ} (hw : CoreMoments ν W K) :
    (∫ y, K y * (targetProduct T (W y) * weylProduct (W y) * G (W y)) ∂ν) =
      ∫ y, K y * (front S T (W y) * G (W y)) ∂ν := by
  have lau : Laur (fun w : Fin N → ℂˣ => targetProduct T w * weylProduct w * G w) :=
    ((Laur.target T).mul .weyl).mul hG
  have h (σ : Equiv.Perm (Fin N)) := rules_agree lau (hw.reindex σ) hw
  have e (y : Υ) : K y * (front S T (W y) * G (W y)) = (S.card:ℂ)⁻¹ * ∑ σ ∈ S,
      K y * (targetProduct T (W y ∘ σ) * weylProduct (W y ∘ σ) * G (W y ∘ σ)) := by
    simp only [front,sym,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    ring
  simp only [e]
  rw [integral_const_mul,integral_finset_sum _ (fun σ _ => (h σ).1),
    sum_congr rfl (fun σ _ => (h σ).2.2),sum_const,nsmul_eq_mul]
  exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne') _).symm

theorem cross_perm (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) (σ : Equiv.Perm (Fin N)) :
    crossProduct z (w ∘ σ) = crossProduct z w := crossProduct_reindex_tail z w σ

theorem sums_perm (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) (σ : Equiv.Perm (Fin N)) :
    sums n f z (w ∘ σ) = sums n f z w := by simp only [sums,tracePower_reindex]

theorem slope_perm (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) (σ : Equiv.Perm (Fin N)) :
    slope n f z (w ∘ σ) = slope n f z w := by
  simp only [slope,sums_perm,tracePower_reindex]
  congr 3
  exact Equiv.sum_comp σ (fun v => (w v:ℂ)⁻¹)

end SignLaws.Master
