import SignLaws.MasterOne
import SignLaws.MasterFar
import Hopkins.TCCore

/-!
# The added parts when the nodes of the core are close together

After division by the mean of the core nodes the integral over the added nodes differs
from an integral that does not contain the core by a factor close to one.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter

variable {d N : ℕ}

/-- The added parts, with or without a last part one. -/
def added (T : List ℕ) (o : Bool) : List ℕ := if o then T++[1] else T

def extra (o : Bool) : ℕ := if o then 1 else 0

theorem added_sum (T : List ℕ) (o : Bool) : (added T o).sum = T.sum + extra o := by
  cases o <;> simp [added,extra]

theorem added_length (T : List ℕ) (o : Bool) : (added T o).length = T.length + extra o := by
  cases o <;> simp [added,extra]

def body (o : Bool) (n : ℕ) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (w : Fin N → ℂˣ) : ℂ :=
  if o then slope n f z w else sums n f z w

/-- The factor that comes from the last part one, after centring. -/
def bend (o : Bool) (f : ℕ → ℕ) (y : Fin d → ℂˣ) (w : Fin N → ℂˣ) : ℂ :=
  if o then (f 1:ℂ)/((d:ℂ)+tracePower w 1) - (∑ i, (y i:ℂ)⁻¹) - ∑ v, (w v:ℂ)⁻¹ else 1

/-- Its value without the added nodes and without fluctuation of the core. -/
def level (o : Bool) (f : ℕ → ℕ) (r : ℝ) : ℝ := if o then r*((f 1:ℝ)/r^2-1) else 1

theorem scale_rule {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ}
    {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ} (h : CoreMoments ν W K) (c : ℂˣ) :
    CoreMoments ν (fun y => scaled c (W y)) K := by
  have he (u : Fin N → ℤ) (x : Υ) : K x * ∏ i, (scaled c (W x) i:ℂ)^u i =
      (∏ i, (c:ℂ)^u i) * (K x * ∏ i, (W x i:ℂ)^u i) := by
    simp only [scaled,Units.val_mul,mul_zpow,prod_mul_distrib]; ring
  constructor
  · intro u; simp only [he]; exact (h.integrable u).const_mul _
  · intro u
    simp only [he,integral_const_mul,h.integral]
    by_cases hu : u = 0
    · simp [hu]
    · simp [hu]

theorem inner_front {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} [SFinite ν]
    {S : Finset (Equiv.Perm (Fin N))} (hS : S.Nonempty) (o : Bool)
    {T : List ℕ} (hl : T.length = N) {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ} (hw : CoreMoments ν W K) :
    inner (added T o) n f z =
      ∫ y, K y * (front S T (W y) * (crossProduct z (W y) * body o n f z (W y))) ∂ν := by
  cases o with
  | false =>
    simp only [added,body,Bool.false_eq_true,if_false]
    rw [inner_zero hl n f z hw]
    exact mean_front hS T ((Laur.cross z).mul (sums_laur n f z))
      (fun σ w => by rw [cross_perm,sums_perm]) hw
  | true =>
    simp only [added,body,if_true]
    rw [inner_one hl hn f z hw]
    exact mean_front hS T ((Laur.cross z).mul (slope_laur n f z))
      (fun σ w => by rw [cross_perm,slope_perm]) hw

theorem front_scaled (S : Finset (Equiv.Perm (Fin N))) (T : List ℕ) (hl : T.length = N) (c : ℂˣ)
    (w : Fin N → ℂˣ) : front S T (scaled c w) = ((c:ℂ)^T.sum)⁻¹ * front S T w := by
  have e (σ : Equiv.Perm (Fin N)) : scaled c w ∘ σ = scaled c (w ∘ σ) := rfl
  simp only [front,e,targetProduct_scaled c T _ hl,weylProduct_scaled,mul_assoc,← mul_sum]
  ring

theorem body_scaled (o : Bool) {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (z : Fin d → ℂˣ)
    (w : Fin N → ℂˣ) (c : ℂˣ) (h1 : 1 ≤ f 1) (hd : 0 < d)
    (hm : tracePower z 1 = (d:ℂ)*(c:ℂ))
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0)
    (hw : (d:ℂ) + tracePower w 1 ≠ 0) :
    body o n f z (scaled c w) = corePowers n f z * traceCorrection n f (scaled c⁻¹ z) w *
      (((c:ℂ)^extra o)⁻¹ * bend o f (scaled c⁻¹ z) w) := by
  have sp : sums n f z (scaled c w) = corePowers n f z * traceCorrection n f (scaled c⁻¹ z) w :=
    corePowers_split n f c z w h
  cases o with
  | false => simp [body,bend,extra,sp]
  | true =>
    simp only [body,bend,extra,if_true,pow_one]
    have c0 := Units.ne_zero c
    let P := tracePower z 1 + tracePower (scaled c w) 1
    have hP : P = (c:ℂ)*((d:ℂ)+tracePower w 1) := by
      unfold P; rw [hm,tracePower_scaled]; ring
    have P0 : P ≠ 0 := by rw [hP]; exact mul_ne_zero c0 hw
    have e1 : (f 1:ℂ) * P^(f 1-1) *
        (∏ k ∈ range (n-1), (tracePower z (k+2) + tracePower (scaled c w) (k+2)) ^ f (k+2)) =
        (f 1:ℂ)/P * sums n f z (scaled c w) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [sums,Nat.succ_eq_add_one,prod_range_succ' _ m,Nat.add_sub_cancel,zero_add]
      have : P^f 1 = P^(f 1-1)*P := by rw [← pow_succ,Nat.sub_add_cancel h1]
      change _ = _ * (_ * P^f 1)
      rw [this]
      field_simp
      ring
    have e2 : ∑ v, (scaled c w v:ℂ)⁻¹ = (c:ℂ)⁻¹*∑ v, (w v:ℂ)⁻¹ := by
      simp only [scaled,Units.val_mul,mul_inv,mul_sum]
    have e3 : ∑ i, (scaled c⁻¹ z i:ℂ)⁻¹ = (c:ℂ)*∑ i, (z i:ℂ)⁻¹ := by
      simp only [scaled,Units.val_mul,Units.val_inv_eq_inv_val,mul_inv,inv_inv,mul_sum]
    change (f 1:ℂ) * P^(f 1-1) * _ - _ = _
    rw [e1,e2,e3,sp,hP]
    field_simp
    ring

theorem centred {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} [SFinite ν]
    {S : Finset (Equiv.Perm (Fin N))} (hS : S.Nonempty) (o : Bool)
    {T : List ℕ} (hl : T.length = N) {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (z : Fin d → ℂˣ) (c : ℂˣ)
    (hf : (added T o).sum ≤ f 1) (h1 : 1 ≤ f 1) (hd : 0 < d) (hm : tracePower z 1 = (d:ℂ)*(c:ℂ))
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≠ 0 → tracePower z k ≠ 0)
    {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ} (hw : CoreMoments ν W K)
    (h0 : ∀ᵐ y ∂ν, (d:ℂ) + tracePower (W y) 1 ≠ 0) :
    inner (added T o) n f z = corePowers n (omitOnes f (added T o).sum) z *
      ∫ y, K y * ((d:ℂ)^(added T o).sum * (front S T (W y) *
        (traceCorrection n f (scaled c⁻¹ z) (W y) * crossProduct (scaled c⁻¹ z) (W y)) *
          bend o f (scaled c⁻¹ z) (W y))) ∂ν := by
  rw [inner_front hS o hl hn f z (scale_rule hw c),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h0] with y hy
  rw [front_scaled S T hl,crossProduct_scaled,body_scaled o hn f z _ c h1 hd hm h hy,
    corePowers_ones n hn f _ hf z,hm,added_sum,pow_add,mul_pow,mul_pow]
  field_simp [Units.ne_zero c]
  ring

theorem bend_near (o : Bool) {f : ℕ → ℕ} {y : Fin d → ℂˣ} {w : Fin N → ℂˣ} {a A b F κ : ℝ}
    (hd : 1 ≤ d) (hdN : 4*(N:ℝ) ≤ d) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hF : 0 ≤ F) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hf : (f 1:ℝ) ≤ F*(d:ℝ)^2) (hκ' : o = true → κ ≤ |(f 1:ℝ)/(d:ℝ)^2-1|)
    (hy' : ∀ i, ‖(y i:ℂ)⁻¹‖ ≤ b) (hm : tracePower y 1 = (d:ℂ))
    (hw : ∀ v, ‖(w v:ℂ)‖ ≤ a) (hw' : ∀ v, ‖(w v:ℂ)⁻¹‖ ≤ A) :
    ∃ m : ℂ, bend o f y w = (level o f d:ℂ) * m ∧
      ‖m-1‖ ≤ (2*F*N+N*A+4*b^3)/κ * (tcVariance y + 1/d) := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have V0 := tcVariance_nonneg y
  cases o with
  | false => exact ⟨1,by simp [bend,level],by rw [sub_self,norm_zero]; positivity⟩
  | true =>
    have k0 := hκ' rfl
    let l := level true f d
    have ld : l = d*((f 1:ℝ)/(d:ℝ)^2-1) := by simp [l,level]
    have la : κ*d ≤ |l| := by
      rw [ld,abs_mul,abs_of_pos dp,mul_comm]
      exact mul_le_mul_of_nonneg_left k0 dp.le
    have lp : 0 < |l| := lt_of_lt_of_le (by positivity) la
    have l0 : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp lp)
    refine ⟨bend true f y w/(l:ℂ),(mul_div_cancel₀ _ l0).symm,?_⟩
    have pt : ‖tracePower w 1‖ ≤ N := by
      refine (tail_trace hw 1).trans ?_
      rw [pow_one]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) ha1
    have half : (d:ℝ)/2 ≤ ‖(d:ℂ)+tracePower w 1‖ := by
      have := norm_sub_le_norm_add (d:ℂ) (tracePower w 1)
      rw [Complex.norm_natCast] at this
      linarith
    have hne : (d:ℂ)+tracePower w 1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have dc : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have lc : (l:ℂ) = (f 1:ℂ)/d - d := by
      rw [ld]; push_cast; field_simp; ring
    let p := tracePower w 1
    have e : bend true f y w - (l:ℂ) = -((f 1:ℂ)*p/((d:ℂ)*((d:ℂ)+p))) -
        (tracePower (fun i => (y i)⁻¹) 1 - (d:ℂ)) - ∑ v, (w v:ℂ)⁻¹ := by
      have : tracePower (fun i => (y i)⁻¹) 1 = ∑ i, (y i:ℂ)⁻¹ := by simp [tracePower]
      rw [this,lc]
      simp only [bend,if_true]
      change (f 1:ℂ)/((d:ℂ)+p) - _ - _ - _ = _
      have hp : (d:ℂ)+p ≠ 0 := hne
      field_simp
      ring
    have b1 : ‖(f 1:ℂ)*p/((d:ℂ)*((d:ℂ)+p))‖ ≤ 2*F*N := by
      rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
        div_le_iff₀ (mul_pos dp (norm_pos_iff.mpr hne))]
      calc (f 1:ℝ)*‖p‖ ≤ (F*(d:ℝ)^2)*N := mul_le_mul hf pt (norm_nonneg _) (by positivity)
        _ = 2*F*N*(d*((d:ℝ)/2)) := by ring
        _ ≤ _ := by gcongr
    have b2 : ‖tracePower (fun i => (y i)⁻¹) 1 - (d:ℂ)‖ ≤ 4*b^3*tcVariance y := by
      have := tc_trace_inv_bound hb hy' hm 1
      norm_num at this
      exact this
    have b3 : ‖∑ v, (w v:ℂ)⁻¹‖ ≤ N*A := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => hw' v).trans_eq ?_)
      simp
    have tot : ‖bend true f y w - (l:ℂ)‖ ≤ 2*F*N + 4*b^3*tcVariance y + N*A := by
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ b2)) b3)
      rwa [norm_neg]
    have e4 : bend true f y w/(l:ℂ) - 1 = (bend true f y w - (l:ℂ))/(l:ℂ) := by
      rw [sub_div,div_self l0]
    rw [e4,norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ lp]
    refine tot.trans ?_
    have g : 0 ≤ (2*F*N+N*A+4*b^3)/κ * (tcVariance y + 1/d) := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left la g)
    have : (2*F*N+N*A+4*b^3)/κ * (tcVariance y + 1/d) * (κ*d) =
        (2*F*N+N*A+4*b^3)*(tcVariance y*d + 1) := by field_simp
    rw [this]
    have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have q := mul_le_mul_of_nonneg_left d1 V0
    have q1 : 0 ≤ (2*F*N+N*A)*(tcVariance y*d) := by positivity
    have q2 : 0 ≤ 4*b^3 := by positivity
    have q3 := mul_le_mul_of_nonneg_left q q2
    nlinarith

section Error
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I T : Ω → ℂ} {e P C H : ℝ}

theorem factor_error (hi : Integrable I μ) (ht : Integrable T μ)
    (ha : (∫ t, ‖I t‖ ∂μ) ≤ C*P) (hs : ‖(∫ t, I t ∂μ) - ((e*P:ℝ):ℂ)‖ ≤ P/8)
    (hp : 0 < P) (hH : 0 ≤ H)
    (he : ∀ᵐ t ∂μ, ∃ m : ℂ, T t = I t * m ∧ ‖m‖ ≤ Real.exp H ∧ (H ≤ 1 → ‖m-1‖ ≤ 7*H)) :
    ‖∫ t, T t ∂μ‖ ≤ (C*Real.exp H)*P ∧
    (H ≤ 1 → 56*H*C ≤ 1 → ‖(∫ t, T t ∂μ) - ((e*P:ℝ):ℂ)‖ ≤ P/4) := by
  constructor
  · have hb : ∀ᵐ t ∂μ, ‖T t‖ ≤ Real.exp H * ‖I t‖ := by
      filter_upwards [he] with t h
      obtain ⟨E,heq,hE,_⟩ := h
      rw [heq,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right hE (norm_nonneg _)
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae ht.norm (hi.norm.const_mul _) hb).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans_eq (by ring)
  · intro hh hc
    have hb : ∀ᵐ t ∂μ, ‖T t - I t‖ ≤ (7*H)*‖I t‖ := by
      filter_upwards [he] with t h
      obtain ⟨E,heq,_,hE⟩ := h
      rw [heq,show I t * E - I t = (E-1)*I t by ring,norm_mul]
      exact mul_le_mul_of_nonneg_right (hE hh) (norm_nonneg _)
    have hl := integral_mono_ae (ht.sub hi).norm (hi.norm.const_mul _) hb
    rw [integral_const_mul] at hl
    have hn : 0 ≤ 7*H := by positivity
    have hx := hl.trans (mul_le_mul_of_nonneg_left ha hn)
    have hdiff : ‖(∫ t, T t ∂μ) - (∫ t, I t ∂μ)‖ ≤ P/8 := by
      rw [← integral_sub ht hi]
      exact (norm_integral_le_integral_norm _).trans (hx.trans (by
        linarith only [mul_le_mul_of_nonneg_right hc hp.le]))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ t, I t ∂μ) _).trans
      ((add_le_add hdiff hs).trans_eq (by ring))
end Error

theorem two_factors {E m : ℂ} {R₁ R₂ : ℝ} (h1 : ‖E‖ ≤ R₁) (h2 : ‖m-1‖ ≤ R₂) :
    ‖Complex.exp E * m‖ ≤ Real.exp (R₁+R₂) ∧
      (R₁+R₂ ≤ 1 → ‖Complex.exp E * m - 1‖ ≤ 7*(R₁+R₂)) := by
  have r1 := (norm_nonneg _).trans h1
  have r2 := (norm_nonneg _).trans h2
  have ne : ‖Complex.exp E‖ ≤ Real.exp R₁ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm E).trans h1)
  have nm : ‖m‖ ≤ 1+R₂ := by
    have := norm_add_le (m-1) 1
    rw [sub_add_cancel,norm_one] at this
    linarith
  constructor
  · rw [norm_mul,Real.exp_add]
    exact mul_le_mul ne (nm.trans (by linarith [Real.add_one_le_exp R₂])) (norm_nonneg _)
      (Real.exp_pos _).le
  · intro h
    have e : Complex.exp E*m - 1 = (Complex.exp E - 1)*m + (m-1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have a := Complex.norm_exp_sub_one_le (h1.trans (by linarith) : ‖E‖ ≤ 1)
    have b := mul_le_mul (a.trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)))
      (nm.trans (by linarith : 1+R₂ ≤ 2)) (norm_nonneg _) (by positivity)
    linarith

/-- The integrand of the added nodes without the core. -/
def ideal (S : Finset (Equiv.Perm (Fin N))) (T : List ℕ) (o : Bool) (f : ℕ → ℕ) (r : ℝ)
    (w : Fin N → ℂˣ) : ℂ :=
  (r:ℂ)^(added T o).sum * (front S T w * Complex.exp (principal f r (fun i => (w i:ℂ))) *
    (level o f r:ℂ))

/-- The estimate for the added nodes that does not contain the core. -/
structure TailRule {Υ : Type*} [MeasurableSpace Υ] (ν : Measure Υ)
    (S : Finset (Equiv.Perm (Fin N))) (T : List ℕ) (o : Bool) (f : ℕ → ℕ) (r a A C e P : ℝ)
    (W : Υ → Fin N → ℂˣ) (K : Υ → ℂ) : Prop where
  moments : CoreMoments ν W K
  disk : ∀ᵐ t ∂ν, ∀ i, ‖(W t i : ℂ)‖ ≤ a ∧ ‖(W t i : ℂ)⁻¹‖ ≤ A
  integrable : Integrable (fun t => K t * ideal S T o f r (W t)) ν
  absolute : (∫ t, ‖K t * ideal S T o f r (W t)‖ ∂ν) ≤ C*P
  signed : ‖(∫ t, K t * ideal S T o f r (W t) ∂ν) - ((e*P:ℝ):ℂ)‖ ≤ P/8

def totalCost (N : ℕ) (a A b F κ : ℝ) : ℝ := errorCost N a b F + (2*F*N+N*A+4*b^3)/κ

theorem totalCost_nonneg {a A b F κ : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hF : 0 ≤ F) (hκ : 0 < κ)
    (hA : 0 ≤ A) : 0 ≤ totalCost N a A b F κ := by
  have := errorCost_nonneg (N := N) ha hb hF
  unfold totalCost
  have : 0 ≤ b := by linarith
  positivity

theorem near {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} [SFinite ν] {A₀ : Layout}
    {S : Finset (Equiv.Perm (Fin N))} (hS : S.Nonempty) (o : Bool)
    {T : List ℕ} (hl : T.length = N) {n : ℕ} (hn : 0 < n) {f : ℕ → ℕ}
    {a A b F κ C e P H : ℝ} {z : Fin A₀.H.length → ℂˣ}
    (hf1 : (added T o).sum ≤ f 1) (h1 : 1 ≤ f 1)
    (ha : 0 ≤ a) (hb : 1 ≤ b) (hab : a*b^2 < 1) (hF : 0 ≤ F) (hκ : 0 < κ) (hA : 0 ≤ A) (hP : 0 < P)
    (hd : 1 ≤ A₀.H.length) (hdN : 4*(N:ℝ) ≤ A₀.H.length) (hfn : ∀ k, n < k → f k = 0)
    (hf : ∀ k, 1 ≤ k → (f k:ℝ) ≤ F*(A₀.H.length:ℝ)^2)
    (hκ' : o = true → κ ≤ |(f 1:ℝ)/(A₀.H.length:ℝ)^2-1|)
    {W : Υ → Fin N → ℂˣ} {K : Υ → ℂ}
    (ht : TailRule ν S T o f A₀.H.length a A C e P W K) (hz : TraceReady n f b H z) (J : ℂ) :
    let U := J * (coreWeyl A₀ z * corePowers n (omitOnes f (added T o).sum) z)
    let V := J * (coreWeyl A₀ z * inner (added T o) n f z)
    let R := totalCost N a A b F κ * (H + 1/A₀.H.length)
    ‖V‖ ≤ P * (C * Real.exp R) * ‖U‖ ∧
      (R ≤ 1 → 56*R*C ≤ 1 → ‖V - ((e*P:ℝ):ℂ)*U‖ ≤ P/4 * ‖U‖) := by
  obtain ⟨c,hm,hy,hy',hV,hr,h₀⟩ := hz
  intro U V R
  let y := scaled c⁻¹ z
  let r := A₀.H.length
  have rp : (0:ℝ) < r := Nat.cast_pos.mpr hd
  have ha1 : a ≤ 1 := by
    have : a ≤ a*b^2 := le_mul_of_one_le_right ha (one_le_pow₀ hb)
    linarith
  have hyc : tracePower y 1 = (r:ℂ) := tc_scaled_center hm
  have hH : 0 ≤ H := (tcVariance_nonneg _).trans hV
  have hc := totalCost_nonneg (N := N) ha hb hF hκ hA
  have hR : 0 ≤ R := mul_nonneg hc (by positivity)
  have hw0 : ∀ᵐ t ∂ν, (r:ℂ) + tracePower (W t) 1 ≠ 0 := by
    filter_upwards [ht.disk] with t h hh
    have p := tail_trace (fun v => (h v).1) 1
    rw [pow_one,eq_neg_of_add_eq_zero_right hh,norm_neg,Complex.norm_natCast] at p
    have : (N:ℝ)*a ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg _) ha1
    have q : (0:ℝ) ≤ N := Nat.cast_nonneg _
    change 4*(N:ℝ) ≤ r at hdN
    linarith
  let I := fun t => K t * ideal S T o f r (W t)
  let G := fun t => K t * ((r:ℂ)^(added T o).sum * (front S T (W t) *
        (traceCorrection n f y (W t) * crossProduct y (W t)) * bend o f y (W t)))
  have eqn := centred hS o hl hn f z c hf1 h1 hd hm h₀ ht.moments hw0
  have he : ∀ᵐ t ∂ν, ∃ m : ℂ, G t = I t * m ∧ ‖m‖ ≤ Real.exp R ∧ (R ≤ 1 → ‖m-1‖ ≤ 7*R) := by
    filter_upwards [ht.disk] with t h
    obtain ⟨E,he,hE⟩ := interaction ha hb hab hF hd hdN hfn hf hy hy' hyc (fun v => (h v).1) hr
    obtain ⟨m,hm1,hm2⟩ := bend_near o hd hdN ha1 hb hF hκ hA (hf 1 le_rfl) hκ' hy' hyc
      (fun v => (h v).1) (fun v => (h v).2)
    have v1 : tcVariance y + 1/(r:ℝ) ≤ H + 1/r := add_le_add hV le_rfl
    have q1 := errorCost_nonneg (N := N) ha hb hF
    have q2 : 0 ≤ (2*F*N+N*A+4*b^3)/κ := by
      have : 0 ≤ b := by linarith
      positivity
    have two := two_factors (hE.trans (mul_le_mul_of_nonneg_left v1 q1))
      (hm2.trans (mul_le_mul_of_nonneg_left v1 q2))
    have eR : errorCost N a b F * (H+1/r) + (2*F*N+N*A+4*b^3)/κ * (H+1/r) = R := by
      unfold R totalCost; ring
    rw [eR] at two
    refine ⟨Complex.exp E * m,?_,two⟩
    simp only [G,I,ideal]
    rw [he,hm1]
    push_cast
    ring
  have small : ¬ Integrable G ν → False := by
    intro hG
    apply hG
    have q := rule_integrable (((front_laur S T).mul ((Laur.cross z).mul (?_ : Laur (fun w =>
      body o n f z w))))) (scale_rule ht.moments c)
    · by_cases z0 : corePowers n (omitOnes f (added T o).sum) z = 0
      · exfalso
        obtain ⟨k,hk,h⟩ := prod_eq_zero_iff.mp z0
        have hk0 := pow_eq_zero_iff'.mp h
        apply h₀ (k+1) (by omega) (by have := mem_range.mp hk; omega) _ hk0.1
        have := hk0.2
        unfold omitOnes at this
        by_cases h' : k+1 = 1
        · rw [h']; omega
        · rwa [if_neg h'] at this
      · have := q.const_mul (corePowers n (omitOnes f (added T o).sum) z)⁻¹
        refine this.congr ?_
        filter_upwards [hw0] with t hy0
        simp only [G,y,r]
        rw [front_scaled S T hl,crossProduct_scaled,body_scaled o hn f z _ c h1 hd hm h₀ hy0,
          corePowers_ones n hn f _ hf1 z,hm,added_sum,pow_add,mul_pow,mul_pow]
        rw [added_sum] at z0
        generalize scaled c⁻¹ z = y'
        field_simp [Units.ne_zero c]
        ring
    · cases o
      · exact sums_laur n f z
      · exact slope_laur n f z
  have hG : Integrable G ν := by
    by_contra h
    exact small h
  have hT := factor_error ht.integrable hG ht.absolute ht.signed hP hR he
  have heq : V = (∫ t, G t ∂ν) * U := by
    unfold V U
    rw [eqn]
    ring
  rw [heq,norm_mul _ U,← sub_mul,norm_mul _ U]
  exact ⟨mul_le_mul_of_nonneg_right (hT.1.trans_eq (mul_comm _ _)) (norm_nonneg _),
    fun h₁ h₂ => mul_le_mul_of_nonneg_right (hT.2 h₁ h₂) (norm_nonneg _)⟩

end SignLaws.Master
