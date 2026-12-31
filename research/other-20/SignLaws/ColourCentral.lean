import SignLaws.ColourCount
import Contour.AllRatios

/-!
# Rows made of blocks, for several colours

For the rows of OPAC-038 with scale taken from `c * n` the sign of the entry at a typical
column depends only on the number of parts equal to one. So the share of negative
entries tends to the probability that a mean of `c` exponential variables is below `γ`.
-/
noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace SignLaws.Colours
open OPAC038 OPAC038.Singletons Hopkins Contour Contour.AllRatios
open OPAC038.WindowLaw (rank A B)

/-- The comparison of the two constant terms for `c` colours. -/
theorem central_colours {c : ℕ} {G : ℕ → (ℕ → ℕ) → Prop} (sup : Supply c G) (hc : 0 < c)
    (γ : ℝ) (hg : 0 < γ) (hu : γ < 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ row, Shift.Constructed c γ n row → ∀ f, Profile n f → G n f →
      1 ≤ f 1 ∧ ∃ X : ℝ, 0 < X ∧ |(A n row f:ℝ) - X| ≤ ε*X ∧
        |(B n row f:ℝ) - (rank row:ℝ)^2*(A n row f:ℝ)| ≤ ε*√((c:ℝ)*n)*X := by
  apply select c hc γ hg hu
  intro S hγ h hs
  subst hγ
  letI := S
  obtain ⟨m,q,H⟩ := Torus.Iterated.Fitted.Outside.small_errors ε hε
  filter_upwards [setup_sample sup h hs m q] with u U
  intro n eq e row hr f hf ok
  obtain ⟨a,rfl,rfl,rfl,-,hm,hq,reg⟩ := U n eq e row hr f hf ok
  obtain ⟨X,p,x,y⟩ := H a hm hq f hf reg
  refine ⟨reg.singleton,X,p,x,?_⟩
  have := h
  subst this
  exact y

/-- The rank of the rows. -/
theorem rank_colours {c n : ℕ} {γ : ℝ} {row : List ℕ} (h : AllScale.Ready γ (c*n))
    (hc : Shift.Constructed c γ n row) :
    AllScale.goal γ (c*n) ≤ (rank row:ℝ) ∧
      (rank row:ℝ) ≤ (1 + 2*AllScale.v (c*n)) * AllScale.goal γ (c*n) := by
  obtain ⟨_,t,hg,x,y,_,_,he,_⟩ := hc
  have hr : rank row = AllScale.N (c*n) + AllScale.B (c*n) + t.sum := by
    rw [he]; exact AllScale.chain_rank ..
  rw [hr]
  exact AllScale.rank_bounds h hg

theorem goal_sq {γ : ℝ} (hg : 0 < γ) (n : ℕ) :
    AllScale.goal γ n^2 = γ/Limit.alpha*√(n:ℝ) := by
  unfold AllScale.goal AllScale.c AllScale.M
  have p : 0 ≤ γ/OPAC038.Tilt.Saddle.alpha := div_nonneg hg.le OPAC038.Limit.alpha_pos.le
  rw [mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt p]
  rfl

theorem sign_low {f A B r X s ε δ : ℝ} (X0 : 0 < X) (s0 : 0 < s) (hε : ε ≤ 1/2) (hδ : 2*ε < δ)
    (a : |A - X| ≤ ε*X) (b : |B - r*A| ≤ ε*s*X) (h : f ≤ r - δ*s) (e0 : 0 < ε) : f*A - B < 0 := by
  have a1 := (abs_le.mp a).1
  have b1 := (abs_le.mp b).1
  have A0 : X/2 ≤ A := by nlinarith only [a1,mul_le_mul_of_nonneg_right hε X0.le]
  have k1 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ A)
  have k2 := mul_le_mul_of_nonneg_left A0 (by nlinarith : 0 ≤ δ*s)
  have k3 : ε*s*X < δ*s*(X/2) := by
    have := mul_lt_mul_of_pos_right hδ (by positivity : 0 < s*X/2)
    linarith only [this]
  linarith only [k1,k2,k3,b1]

theorem sign_high {f A B r X s ε δ : ℝ} (X0 : 0 < X) (s0 : 0 < s) (hε : ε ≤ 1/2) (hδ : 2*ε < δ)
    (a : |A - X| ≤ ε*X) (b : |B - r*A| ≤ ε*s*X) (h : r + δ*s ≤ f) (e0 : 0 < ε) : 0 < f*A - B := by
  have a1 := (abs_le.mp a).1
  have b1 := (abs_le.mp b).2
  have A0 : X/2 ≤ A := by nlinarith only [a1,mul_le_mul_of_nonneg_right hε X0.le]
  have k1 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ A)
  have k2 := mul_le_mul_of_nonneg_left A0 (by nlinarith : 0 ≤ δ*s)
  have k3 : ε*s*X < δ*s*(X/2) := by
    have := mul_lt_mul_of_pos_right hδ (by positivity : 0 < s*X/2)
    linarith only [this]
  linarith only [k1,k2,k3,b1]

section Palette
variable [Palette]

/-- The rows of blocks for the palette. -/
def BlockRows (γ : ℝ) (e : ℕ → List ℕ) : Prop :=
  ∀ᶠ n in atTop, Shift.Constructed pal γ n (e n) ∧ Reduction.Valid n (e n) ∧
    (e n).getLast? = some 1

theorem block_rows {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) : ∃ e, BlockRows γ e := by
  classical
  have h := rows_exist pal_pos γ hg hu
  refine ⟨fun n => if h : ∃ row, Shift.Constructed pal γ n row ∧ Reduction.Valid n row ∧
      row.getLast? = some 1 then Classical.choose h else [],?_⟩
  filter_upwards [h] with n hn
  rw [dif_pos hn]
  exact Classical.choose_spec hn

/-- The entries of one sign in a sequence of rows. -/
def Marked (neg : Bool) (e : ℕ → List ℕ) (n : ℕ) (f : ℕ → ℕ) : Prop :=
  if neg then Character.value n (e n) f < 0 else 0 < Character.value n (e n) f

theorem stretch_eq (n : ℕ) : √((pal:ℝ)*n) = Limit.alpha*stretch Limit.alpha n := by
  unfold stretch
  rw [mul_div_cancel₀ _ Limit.alpha_pos.ne']
  push_cast; rfl

theorem block_input {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) {e : ℕ → List ℕ} (he : BlockRows γ e)
    (neg : Bool) (x : ℕ → ℝ) (hx : if neg then x 1 < γ else γ < x 1) :
    Input (stretch Limit.alpha) x (Marked neg e) (fun n f => Palette.bad n f = false) := by
  intro m hm f hf ht hl
  have ap := Limit.alpha_pos
  have lim : Tendsto (fun i => (f i 1:ℝ)/stretch Limit.alpha (m i)) atTop (𝓝 (x 1)) := by
    simpa using hl.1 1 one_pos
  let δ := |x 1 - γ|/(4*Limit.alpha)
  have xne : x 1 ≠ γ := by cases neg <;> simp at hx <;> [exact hx.ne'; exact hx.ne]
  have d0 : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr xne)) (by positivity)
  have dα : 4*Limit.alpha*δ = |x 1 - γ| := mul_div_cancel₀ _ (by positivity)
  let ε := min (1/2) (δ/4)
  have e0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have e1 : ε ≤ 1/2 := min_le_left _ _
  have e2 : ε ≤ δ/4 := min_le_right _ _
  have tail := pal_tendsto.comp hm.tendsto_atTop
  have vs : Tendsto (fun i => (1+2*AllScale.v (pal*m i))^2*(γ/Limit.alpha)) atTop
      (𝓝 (γ/Limit.alpha)) := by
    have := (((AllScale.v_small.comp tail).const_mul 2).const_add 1).pow 2 |>.mul_const (γ/Limit.alpha)
    simpa using this
  have near := lim.eventually (Metric.ball_mem_nhds (x 1) (by positivity : 0 < 2*Limit.alpha*δ))
  filter_upwards [hm.tendsto_atTop.eventually (central_colours Palette.supply pal_pos γ hg hu ε e0),
    hm.tendsto_atTop.eventually he,tail.eventually (AllScale.ready hg hu),
    vs.eventually (gt_mem_nhds (show γ/Limit.alpha < γ/Limit.alpha+δ by linarith)),near,
    hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i cen row rd vi nr mp
  obtain ⟨cons,_,last⟩ := row
  obtain ⟨one,X,X0,a,b⟩ := cen _ cons (f i) ((mem_columns _ _).mp (hf i)) (ht i)
  have id := WindowLaw.identity (m i) (e (m i)) (f i) last one
  obtain ⟨r1,r2⟩ := rank_colours rd cons
  have sp := stretch_pos mp
  have se := stretch_eq (m i)
  set s := √((pal:ℝ)*m i) with hs
  have s0 : 0 < s := by rw [se]; positivity
  have gsq := goal_sq hg (pal*m i)
  rw [show √((pal*m i:ℕ):ℝ) = s by rw [hs]; push_cast; rfl] at gsq
  have g0 : 0 ≤ AllScale.goal γ (pal*m i) :=
    mul_nonneg (AllScale.c_pos hg).le (Real.sqrt_nonneg _)
  have q1 : γ/Limit.alpha*s ≤ (rank (e (m i)):ℝ)^2 := by
    rw [← gsq]; exact pow_le_pow_left₀ g0 r1 2
  have q2 : (rank (e (m i)):ℝ)^2 ≤ (γ/Limit.alpha+δ)*s := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) r2 2).trans ?_
    rw [mul_pow,gsq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right vi.le s0.le
  have cast : ((Character.value (m i) (e (m i)) (f i):ℤ):ℝ) =
      (f i 1:ℝ)*(A (m i) (e (m i)) (f i):ℝ) - (B (m i) (e (m i)) (f i):ℝ) := by
    rw [id]; push_cast; rfl
  set y := (f i 1:ℝ)/stretch Limit.alpha (m i)
  replace nr : y ∈ Metric.ball (x 1) (2*Limit.alpha*δ) := nr
  rw [Real.ball_eq_Ioo] at nr
  have fs : (f i 1:ℝ) = y/Limit.alpha*s := by
    rw [se,← mul_assoc,div_mul_cancel₀ _ ap.ne']
    exact (div_mul_cancel₀ _ sp.ne').symm
  cases neg
  · simp only [Bool.false_eq_true,if_false] at hx
    rw [abs_of_pos (sub_pos.mpr hx)] at dα
    have hy : γ/Limit.alpha+2*δ ≤ y/Limit.alpha := by
      rw [← sub_nonneg]
      have : y/Limit.alpha-(γ/Limit.alpha+2*δ) = (y-γ-2*Limit.alpha*δ)/Limit.alpha := by
        field_simp; ring
      rw [this]
      exact div_nonneg (by linarith only [nr.1,dα]) ap.le
    have k := mul_le_mul_of_nonneg_right hy s0.le
    rw [← fs] at k
    have := sign_high (f:=(f i 1:ℝ)) (δ:=δ) X0 s0 e1 (by linarith) a b (by linarith only [k,q2]) e0
    simp only [Marked,Bool.false_eq_true,if_false]
    rw [← cast] at this
    exact_mod_cast this
  · simp only [if_true] at hx
    rw [abs_of_neg (sub_neg.mpr hx)] at dα
    have hy : y/Limit.alpha ≤ γ/Limit.alpha-δ := by
      rw [← sub_nonneg]
      have : γ/Limit.alpha-δ-y/Limit.alpha = (γ-y-Limit.alpha*δ)/Limit.alpha := by
        field_simp; ring
      rw [this]
      have := mul_pos ap d0
      exact div_nonneg (by linarith only [nr.2,dα,this]) ap.le
    have k := mul_le_mul_of_nonneg_right hy s0.le
    rw [← fs] at k
    have := sign_low (f:=(f i 1:ℝ)) (δ:=δ) X0 s0 e1 (by linarith) a b (by linarith only [k,q1]) e0
    simp only [Marked,if_true]
    rw [← cast] at this
    exact_mod_cast this

theorem block_share (rare : Rare) {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) {e : ℕ → List ℕ}
    (he : BlockRows γ e) (neg : Bool) {b : ℝ}
    (hb : b < model.real {ω | if neg then exponentialX ω 1 < γ else γ < exponentialX ω 1}) :
    ∀ᶠ n in atTop, b < (num pal n (fun F => Marked neg e n (tot F)):ℝ)/Growth.coloured pal n :=
  count_transfer (V:=Marked neg e) (typ:=fun n f => Palette.bad n f = false) rare
    (Eventually.of_forall fun ω hω => block_input hg hu he neg (exponentialX ω) hω) hb

end Palette
end SignLaws.Colours
