import SignLaws.LongEnds

/-!
# Asymptotic independence of the ends

For almost independent end places the expectation of a product of bounded factors, also with one or
two prescribed excited places, is asymptotic to the product of the expectations.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Limit

theorem q_win {n : ℕ} {T : ℝ} (hs : 0 < sc n) {i : ℕ} (hi : i ∈ win n T) :
    q n i ≤ exp T*rate n ∧ |site n i| ≤ 3*sc n*log (sc n) := by
  obtain ⟨-,a,b⟩ := mem_filter.mp hi
  constructor
  · unfold q
    have : exp T*rate n = exp (T - log (sc n)) := by
      rw [exp_sub,exp_log hs,sc_rate]; ring
    rw [this]
    exact exp_le_exp.mpr (by linarith)
  · rw [sc_rate,div_mul_eq_mul_div,one_mul,div_le_iff₀ hs] at b
    linarith

theorem near_window (J : ℕ) : ∀ᶠ n : ℕ in atTop, (J:ℝ)^2 + J*(3*sc n*log (sc n)) ≤ √(n:ℝ)*(log (n:ℝ))^2 := by
  have a := alpha_pos
  -- both terms are small compared with √n (log n)²
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc : ∀ᶠ n : ℕ in atTop, sc n ≤ n := by
    have := (tendsto_const_nhds (x:=(1/alpha:ℝ)).div_atTop grow_sqrt).eventually_le_const one_pos
    filter_upwards [this,eventually_gt_atTop 0] with n h hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    have r : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
    rw [div_le_one r] at h
    calc sc n = √(n:ℝ)*(1/alpha) := by unfold sc; ring
      _ ≤ √(n:ℝ)*√n := mul_le_mul_of_nonneg_left h r.le
      _ = n := Real.mul_self_sqrt np.le
  filter_upwards [l.eventually_ge_atTop ((J:ℝ)^2+3*J/alpha+1),hc,sc_top.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h1 h2 h3 hn
  simp only [Function.comp] at h1
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have r : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr np
  have l2 : log (sc n) ≤ log n := log_le_log (by linarith) h2
  have l0 : 0 ≤ log (sc n) := log_nonneg h3
  set ℓ := log (n:ℝ)
  have p1 : (0:ℝ) ≤ 3*J/alpha := by positivity
  have p2 : (0:ℝ) ≤ (J:ℝ)^2 := by positivity
  have ℓ1 : 1 ≤ ℓ := by linarith
  have e : (J:ℝ)*(3*sc n*log (sc n)) = √(n:ℝ)*((3*J/alpha)*log (sc n)) := by unfold sc; ring
  have x1 : (3*J/alpha)*log (sc n) ≤ (3*J/alpha)*ℓ := mul_le_mul_of_nonneg_left l2 p1
  have x2 : (J:ℝ)^2 ≤ (J:ℝ)^2*ℓ := le_mul_of_one_le_right p2 ℓ1
  have x3 : ((J:ℝ)^2+3*J/alpha)*ℓ ≤ ℓ^2 := by
    rw [sq ℓ]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [e]
  calc _ ≤ √(n:ℝ)*(J:ℝ)^2 + √(n:ℝ)*((3*J/alpha)*log (sc n)) :=
        add_le_add_right (le_mul_of_one_le_left p2 r) _
    _ = √(n:ℝ)*((J:ℝ)^2 + (3*J/alpha)*log (sc n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem near_le : ∀ᶠ n : ℕ in atTop, √(n:ℝ)*(log (n:ℝ))^2 ≤ n := by
  have := (log_small 2 (show (0:ℝ) < 1/2 by norm_num)).eventually_le_const one_pos
  filter_upwards [this,eventually_gt_atTop 0] with n h hn
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have r : 0 < √(n:ℝ) := Real.sqrt_pos.mpr np
  rw [← sqrt_eq_rpow,rpow_two,div_le_one r] at h
  calc _ ≤ √(n:ℝ)*√n := mul_le_mul_of_nonneg_left h r.le
    _ = n := Real.mul_self_sqrt np.le

theorem sharp_core {pm P Q X V H ε : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (sh : |pm/P*(Q⁻¹*X) - 1| < min (ε/4) 1) (e1 : 1 ≤ X) (e2 : 1 - ε/4 ≤ X⁻¹)
    (lo : H ≤ pm) (up : pm ≤ H+V) (viol : V ≤ ε/4*(Q*P)) : |H - Q*P| ≤ ε*(Q*P) := by
  obtain ⟨Y,hY⟩ : ∃ Y, Y = pm/(Q*P) := ⟨_,rfl⟩
  have pmY : pm = Y*(Q*P) := by rw [hY]; field_simp
  have X0 : 0 < X := by linarith
  have e0 : 0 < ε := by
    have := (abs_nonneg _).trans_lt (sh.trans_le (min_le_left _ _)); linarith
  have shY : |Y*X - 1| < min (ε/4) 1 := by
    have : pm/P*(Q⁻¹*X) = Y*X := by rw [pmY]; field_simp; ring
    rwa [this] at sh
  have a := abs_lt.mp (shY.trans_le (min_le_left _ _))
  have b := abs_lt.mp (shY.trans_le (min_le_right _ _))
  have Y0 : 0 < Y := by
    by_contra k
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp k) X0.le
    linarith
  have Yu : Y ≤ 1+ε/4 := by
    have := mul_le_mul_of_nonneg_left e1 Y0.le
    linarith
  have Yl : 1-ε/2 ≤ Y := by
    rcases le_total (1-ε/2) 0 with k|k
    · linarith
    · have x1 : (1-ε/4)*(1-ε/4) ≤ (Y*X)*X⁻¹ :=
        mul_le_mul (by linarith) e2 (by linarith) (by positivity)
      have : (Y*X)*X⁻¹ = Y := by field_simp
      nlinarith [sq_nonneg ε]
  have Qp : 0 < Q*P := by positivity
  rw [pmY] at lo up
  have a1 := mul_le_mul_of_nonneg_right Yu Qp.le
  have a2 := mul_le_mul_of_nonneg_right Yl Qp.le
  generalize Q*P = Z at *
  have : 0 < ε*Z := by positivity
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 600000 in
/-- The sharp number of the bead sets with few excited places near the ends. -/
theorem hits_sharp (T : ℝ) (J : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ E ⊆ win n T, E.card ≤ J →
      |(hits n E:ℝ) - (∏ i ∈ E, q n i)*p n| ≤ ε*((∏ i ∈ E, q n i)*p n) := by
  obtain ⟨C,hC,h⟩ := hits_lower
  have a := alpha_pos
  have near := near_window J
  have le := near_le
  have small1 : ∀ᶠ n : ℕ in atTop, rate n*((J:ℝ)^2) ≤ ε/2 := by
    have := rate_zero.mul_const ((J:ℝ)^2)
    rw [zero_mul] at this
    exact this.eventually_le_const (by positivity)
  have small2 : ∀ᶠ n : ℕ in atTop, C*(J*(exp T*rate n)) ≤ ε/4 := by
    have := ((rate_zero.const_mul (exp T)).const_mul (J:ℝ)).const_mul C
    simp only [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  filter_upwards [h,near,le,small1,small2,ratio_sharp (show 0 < min (ε/4) 1 by positivity),
    sc_top.eventually_ge_atTop 1,eventually_gt_atTop 0] with n h h1 h2 h3 h4 h5 h6 hn E hE hJ
  have s0 : 0 < sc n := by linarith
  have rp := rate_pos hn
  have pp := positive_p n
  have cJ : (E.card:ℝ) ≤ J := by exact_mod_cast hJ
  have cJ2 : (E.card:ℝ)^2 ≤ (J:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) cJ 2
  have Sb : ∑ i ∈ E, |site n i| ≤ J*(3*sc n*log (sc n)) := by
    refine (sum_le_card_nsmul _ _ _ fun i hi => (q_win s0 (hE hi)).2).trans ?_
    rw [nsmul_eq_mul]
    have : 0 ≤ log (sc n) := log_nonneg h6
    exact mul_le_mul_of_nonneg_right cJ (by positivity)
  have S0 : 0 ≤ ∑ i ∈ E, |site n i| := sum_nonneg fun i _ => abs_nonneg _
  have J2 : 0 ≤ (J:ℝ)^2 := by positivity
  obtain ⟨m,d,hd,hm,lo,up⟩ := h E (by linarith)
  have hd' : (d:ℝ) ≤ (J:ℝ)^2 := by
    have : (d:ℝ) ≤ (E.card:ℝ)^2 := by exact_mod_cast hd
    linarith
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have mn : m ≤ n := by
    have : (m:ℝ) ≤ n := by linarith
    exact_mod_cast this
  have cast : ((n-m:ℕ):ℝ) = ∑ i ∈ E, |site n i| + d/2 := by rw [Nat.cast_sub mn]; linarith
  have sh := h5 (n-m) (by unfold Near; rw [cast]; linarith)
  rw [Nat.sub_sub_self mn,cast] at sh
  have Qe := q_prod n E
  set Q := ∏ i ∈ E, q n i
  set S := ∑ i ∈ E, |site n i|
  have Q0 : 0 < Q := by rw [Qe]; exact exp_pos _
  have ex : exp (rate n*(S+d/2)) = Q⁻¹*exp (rate n*(d/2)) := by
    rw [Qe,← exp_neg,neg_neg,← exp_add]; congr 1; ring
  rw [ex] at sh
  have e1 : 1 ≤ exp (rate n*(d/2)) := one_le_exp (by positivity)
  set X := exp (rate n*(d/2))
  have e2 : 1 - ε/4 ≤ X⁻¹ := by
    unfold X; rw [← exp_neg]
    have := add_one_le_exp (-(rate n*(d/2)))
    have : rate n*d ≤ rate n*(J:ℝ)^2 := mul_le_mul_of_nonneg_left hd' rp.le
    linarith
  have Qp : 0 < Q*p n := mul_pos Q0 pp
  clear_value X
  have qs : ∑ i ∈ E, q n i ≤ J*(exp T*rate n) := by
    refine (sum_le_card_nsmul _ _ _ fun i hi => (q_win s0 (hE hi)).1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right cJ (by positivity)
  have viol : C*Q*(∑ i ∈ E, q n i)*p n ≤ ε/4*(Q*p n) := by
    clear_value Q S
    generalize ∑ i ∈ E, q n i = Z at qs ⊢
    have z := (mul_le_mul_of_nonneg_left qs hC.le).trans h4
    have z' := mul_le_mul_of_nonneg_right z Qp.le
    refine le_trans (le_of_eq ?_) z'
    ring
  exact sharp_core pp Q0 sh e1 e2 lo up viol

/-- The number of the sets with excited places `F` and with a product over the other places. -/
def wsum (n : ℕ) (T : ℝ) (F : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ B ∈ (beads n n).filter (fun B => ∀ i ∈ F, exc n i B),
    ∏ i ∈ win n T \ F, (1 + if exc n i B then w i else 0)

theorem wsum_expand (n : ℕ) (T : ℝ) (F : Finset ℕ) (w : ℕ → ℝ) :
    wsum n T F w = ∑ E ∈ (win n T \ F).powerset, (∏ i ∈ E, w i)*(hits n (F ∪ E):ℝ) := by
  unfold wsum
  have a (B : Finset ℕ) : ∏ i ∈ win n T \ F, (1 + if exc n i B then w i else 0) =
      ∑ E ∈ (win n T \ F).powerset, if ∀ i ∈ E, exc n i B then ∏ i ∈ E, w i else 0 := by
    have := prod_add (fun i => if exc n i B then w i else 0) (fun _ => (1:ℝ)) (win n T \ F)
    simp only [prod_const_one,mul_one] at this
    rw [prod_congr rfl fun i _ => add_comm (1:ℝ) _,this]
    refine sum_congr rfl fun E _ => ?_
    split_ifs with h
    · exact prod_congr rfl fun i hi => if_pos (h i hi)
    · push_neg at h
      obtain ⟨i,hi,x⟩ := h
      exact prod_eq_zero hi (if_neg x)
  simp_rw [a]
  rw [sum_comm]
  refine sum_congr rfl fun E _ => ?_
  rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_comm]
  congr 2
  unfold hits
  congr 1
  ext B
  simp only [mem_filter,mem_union]
  constructor
  · rintro ⟨a,b,c⟩; exact ⟨a,fun i hi => hi.elim (b i) (c i)⟩
  · rintro ⟨a,b⟩; exact ⟨a,fun i hi => b i (Or.inl hi),fun i hi => b i (Or.inr hi)⟩

/-- Asymptotic independence. -/
theorem independent (T : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ F ⊆ win n T, F.card ≤ N → ∀ w : ℕ → ℝ, (∀ i, |w i| ≤ 2) →
      |wsum n T F w - (∏ i ∈ F, q n i)*(∏ i ∈ win n T \ F, (1+w i*q n i))*p n| ≤
        ε*((∏ i ∈ F, q n i)*p n) := by
  obtain ⟨C,hC,up⟩ := hits_upper
  set K := 4*exp T with hK
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, (C+1)/2^J*exp (4*K) ≤ ε/2 := by
    have : Tendsto (fun J : ℕ => (C+1)*exp (4*K)*(1/2:ℝ)^J) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).const_mul ((C+1)*exp (4*K))
      rwa [mul_zero] at this
    obtain ⟨J,h⟩ := (this.eventually_le_const (show 0 < ε/2 by positivity)).exists
    refine ⟨J,le_trans (le_of_eq ?_) h⟩
    rw [one_div,inv_pow]; ring
  set η := ε/2/exp (2*K)
  have η0 : 0 < η := by positivity
  filter_upwards [up,hits_sharp T (N+J) η0,far_sum] with n up sh fs F hF hN w hw
  have pp := positive_p n
  set Q := ∏ i ∈ F, q n i
  have Q0 : 0 < Q := prod_pos fun i _ => q_pos _ _
  have Qp : 0 < Q*p n := mul_pos Q0 pp
  have dj (E : Finset ℕ) (hE : E ⊆ win n T \ F) : Disjoint F E :=
    disjoint_sdiff_self_right.mono_right hE
  have pu (E : Finset ℕ) (hE : E ⊆ win n T \ F) : ∏ i ∈ F ∪ E, q n i = Q*∏ i ∈ E, q n i :=
    prod_union (dj E hE)
  have x := expand_near (win n T \ F) (q n) w (fun E => (hits n (F ∪ E):ℝ)/(Q*p n))
    (K:=K) (C:=C) (η:=η) J (fun i => (q_pos n i).le) ?_ hw η0.le hC.le
    (fun E _ => by positivity) ?_ ?_
  · have e : η*exp (2*K) = ε/2 := by unfold η; exact div_mul_cancel₀ _ (exp_pos _).ne'
    rw [e] at x
    have x := x.trans (add_le_add_left hJ _)
    have s : ∑ E ∈ (win n T \ F).powerset, (∏ i ∈ E, w i)*((hits n (F ∪ E):ℝ)/(Q*p n)) =
        wsum n T F w/(Q*p n) := by
      rw [wsum_expand,sum_div]; exact sum_congr rfl fun E _ => by ring
    rw [s] at x
    have y : wsum n T F w - Q*(∏ i ∈ win n T \ F, (1+w i*q n i))*p n =
        (wsum n T F w/(Q*p n) - ∏ i ∈ win n T \ F, (1+w i*q n i))*(Q*p n) := by
      field_simp; ring
    rw [y,abs_mul,abs_of_pos Qp]
    exact mul_le_mul_of_nonneg_right (by linarith) Qp.le
  · refine (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (q_pos n i).le).trans (fs T)
    obtain ⟨a,b,-⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    exact mem_filter.mpr ⟨a,b⟩
  · intro E hE
    beta_reduce
    rw [div_le_iff₀ Qp]
    refine (up _).trans_eq ?_
    rw [pu E hE]; ring
  · intro E hE hc
    have := sh (F ∪ E) (union_subset hF (hE.trans sdiff_subset))
      ((card_union_le _ _).trans (by omega))
    rw [pu E hE] at this
    beta_reduce
    have z : (hits n (F ∪ E):ℝ)/(Q*p n) - ∏ i ∈ E, q n i =
        ((hits n (F ∪ E):ℝ) - Q*(∏ i ∈ E, q n i)*p n)/(Q*p n) := by field_simp; ring
    rw [z,abs_div,abs_of_pos Qp,div_le_iff₀ Qp]
    refine this.trans_eq ?_
    ring

end SignLaws.Long
