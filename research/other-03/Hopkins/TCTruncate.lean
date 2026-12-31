import Hopkins.TCMany

/-!
# Removing high frequencies from the inner integral

The tail has fixed total degree. For an added cycle longer than that
degree, the tail part of the trace makes no contribution. We show this
by evaluating on arbitrarily small circles, with a bound uniform in
their radius. This extraction does not divide by a core trace.
-/
noncomputable section
namespace Hopkins
open Finset MeasureTheory OPAC038 Filter
open scoped Topology

def lowProfile (D : ℕ) (f : ℕ → ℕ) (k : ℕ) := if k ≤ D then f k else 0
def highProfile (D : ℕ) (f : ℕ → ℕ) (k : ℕ) := if k ≤ D then 0 else f k

private def addCycle (f : ℕ → ℕ) (j k : ℕ) := f k + if k = j+1 then 1 else 0

private theorem addCycle_prod {n j : ℕ} (f : ℕ → ℕ) (hj : j ∈ range n) (p : ℕ → ℂ) :
    (∏ i ∈ range n, p i ^ addCycle f j (i+1)) =
    (∏ i ∈ range n, p i ^ f (i+1)) * p j := by
  simp only [addCycle,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single_of_mem j hj]
  · simp
  · intro i _ hij
    simp [hij]

private def truncConst (A : Layout) (n : ℕ) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ) :=
  ‖targetProduct A.H z * weylProduct z‖ * 2^28 * 3^(8*A.H.length) *
    (∏ k ∈ range n, (‖tracePower z (k+1)‖ + 8)^(f (k+1))) * 8

private theorem trunc_kernel (A : Layout) (L n : ℕ) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ)
    (w : Fin 8 → ℂˣ) (hL : 3 ≤ L) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2)
    {j : ℕ} (hj : j ∈ range n) (hD : tailDegree A.first A.second L < j+1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hw : ∀ i, ‖(w i:ℂ)‖ = ρ) :
    ‖eightKernel A.H A.first A.second L n (addCycle f j) z w -
      eightKernel A.H A.first A.second L n f z w * tracePower z (j+1)‖ ≤
      truncConst A n f z * ρ := by
  have he :
      eightKernel A.H A.first A.second L n (addCycle f j) z w =
      eightKernel A.H A.first A.second L n f z w *
        (tracePower z (j+1) + tracePower w (j+1)) := by
    rw [eightKernel_split _ _ _ _ _ _ _ _ rfl,eightKernel_split _ _ _ _ _ _ _ _ rfl,
      addCycle_prod f hj (fun i => tracePower z (i+1) + tracePower w (i+1)),← mul_assoc]
  rw [he,mul_add,add_sub_cancel_left,norm_mul]
  have hw' : ‖tracePower w (j+1)‖ ≤ 8*ρ^(j+1) := by
    unfold tracePower
    apply (norm_sum_le _ _).trans_eq
    simp [norm_pow, hw]
  have hpow : (ρ ^ tailDegree A.first A.second L)⁻¹ * ρ^(j+1) ≤ ρ := by
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity),mul_comm,← pow_succ]
    exact pow_le_pow_of_le_one hρ.le hρ' hD
  have hprod : (∏ k ∈ range n, (‖tracePower z (k+1)‖ + 8*ρ^(k+1))^(f (k+1))) ≤
      ∏ k ∈ range n, (‖tracePower z (k+1)‖ + 8)^(f (k+1)) := by
    apply prod_le_prod (fun _ _ => by positivity)
    intro k _
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ hρ.le hρ'))
  have hb : (1+ρ*2)^(8*A.H.length) ≤ 3^(8*A.H.length) :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hρ']) _
  have ht := tc_many_kernel A.H A.first A.second L n f z w rfl hL hρ hz hw
  apply (mul_le_mul (ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
    hprod (prod_nonneg fun _ _ => by positivity) (by positivity))) hw' (norm_nonneg _)
      (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hpow (show 0 ≤ truncConst A n f z by
    unfold truncConst
    positivity))
  unfold truncConst
  exact le_of_eq (by ring)

variable {g g' : ℂ → ℂ} {q₁ q₂ u v : ℝ} {a b : ℂ}
attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] circleMeasure circleProb

private theorem peak_addCycle (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ)
    (hL : 3 ≤ L) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2)
    {j : ℕ} (hj : j ∈ range n) (hD : tailDegree A.first A.second L < j+1) :
    peakIntegral ha hb A L n (addCycle f j) z (fun _ => 1) =
      peakIntegral ha hb A L n f z (fun _ => 1) * tracePower z (j+1) := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have hlim : Tendsto (fun ρ : ℝ => truncConst A n f z * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).const_mul (truncConst A n f z)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ρ hρ hρ'
  change 0 < ρ at hρ
  change ρ < 1 at hρ'
  let rad := fun _ : Fin 8 => Units.mk0 (ρ:ℂ) (Complex.ofReal_ne_zero.mpr hρ.ne')
  have hw (x : RowTorus 7) (i : Fin 8) : ‖(torusNodes rad x i:ℂ)‖ = ρ := by
    rw [torusNodes,Units.val_mk0,norm_mul,fourier_one,Circle.norm_coe,mul_one]
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg hρ.le)
  have htor := torus_moments (r:=7) rad
  have hi (p : ℕ → ℕ) := (inner_independent htor htor A.H A.first A.second L n hn p z).1
  rw [peakIntegral_as_unaveraged ha hb A L n hn _ z _ htor,
    peakIntegral_as_unaveraged ha hb A L n hn f z _ htor,← integral_mul_const,
    ← integral_sub (hi _) ((hi _).mul_const _)]
  have hu := norm_integral_le_of_norm_le_const (μ := torusMeasure 7)
    (Filter.Eventually.of_forall fun x => trunc_kernel A L n f z _ hL hz hj hD hρ hρ'.le (hw x))
  simpa only [one_mul,Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using hu

private theorem peak_high (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f t : ℕ → ℕ) (z : Fin A.H.length → ℂˣ)
    (hL : 3 ≤ L) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2)
    (ht : ∀ k, k ≤ tailDegree A.first A.second L → t k = 0)
    (m : ℕ) (hm : ∑ i ∈ range n, t (i+1) < m) :
    peakIntegral ha hb A L n (f+t) z (fun _ => 1) =
      peakIntegral ha hb A L n f z (fun _ => 1) * corePowers n t z := by
  induction m generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero _ hm)
  | succ m ih =>
    by_cases hp : ∃ j ∈ range n, 0 < t (j+1)
    · obtain ⟨j,hj,hjt⟩ := hp
      have hD : tailDegree A.first A.second L < j+1 := by
        by_contra! h
        exact hjt.ne' (ht _ h)
      let u := fun k => t k - (if k = j+1 then 1 else 0)
      have hut (k : ℕ) : u k ≤ t k := Nat.sub_le _ _
      have hu : ∀ k, k ≤ tailDegree A.first A.second L → u k = 0 := by
        intro k hk
        exact Nat.eq_zero_of_le_zero ((hut k).trans_eq (ht k hk))
      have hum : ∑ i ∈ range n, u (i+1) < m := by
        apply lt_of_lt_of_le _ (Nat.le_of_lt_succ hm)
        exact sum_lt_sum (fun i _ => hut (i+1)) ⟨j,hj,by simp [u]; omega⟩
      have he : t = addCycle u j := by
        funext k
        by_cases hk : k = j+1
        · subst k
          simp [addCycle,u,Nat.sub_add_cancel hjt]
        · simp [addCycle,u,hk]
      have he' : f+t = addCycle (f+u) j := by
        rw [he]
        funext k
        simp [addCycle,add_assoc]
      have hcore : corePowers n t z = corePowers n u z * tracePower z (j+1) := by
        rw [he]
        exact addCycle_prod u hj (fun i => tracePower z (i+1))
      rw [he',hcore,peak_addCycle ha hb A L n hn _ z hL hz hj hD,ih u hu hum,mul_assoc]
    · push_neg at hp
      have ht' (i : ℕ) (hi : i ∈ range n) : t (i+1) = 0 := Nat.eq_zero_of_le_zero (hp i hi)
      have hc : corePowers n t z = 1 := by
        apply prod_eq_one
        intro i hi
        rw [ht' i hi,pow_zero]
      have htor := torus_moments (r:=7) (fun _ => 1)
      rw [hc,mul_one,peakIntegral_as_unaveraged ha hb A L n hn _ z _ htor,
        peakIntegral_as_unaveraged ha hb A L n hn f z _ htor]
      apply integral_congr_ae
      filter_upwards with x
      rw [eightKernel_split _ _ _ _ _ _ _ _ rfl,eightKernel_split _ _ _ _ _ _ _ _ rfl]
      congr 2
      apply prod_congr rfl
      intro i hi
      rw [Pi.add_apply,ht' i hi,add_zero]

/-- All core traces above the tail degree can be retained exactly. -/
theorem symPeak_truncate (ha : PeakWitness g q₁ u a) (hb : PeakWitness g' q₂ v b)
    (A : Layout) (L n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (z : Fin A.H.length → ℂˣ)
    (hL : 3 ≤ L) (hz : ∀ i, ‖(z i:ℂ)⁻¹‖ ≤ 2) :
    symPeak ha hb A L n f z =
      symPeak ha hb A L n (lowProfile (tailDegree A.first A.second L) f) z *
      corePowers n (highProfile (tailDegree A.first A.second L) f) z := by
  let D := tailDegree A.first A.second L
  have he : lowProfile D f + highProfile D f = f := by
    funext k
    by_cases hk : k ≤ D <;> simp [lowProfile,highProfile,hk]
  have hp (π : Equiv.Perm (Fin A.H.length)) :
      peakIntegral ha hb A L n f (z ∘ π) (fun _ => 1) =
        peakIntegral ha hb A L n (lowProfile D f) (z ∘ π) (fun _ => 1) *
          corePowers n (highProfile D f) z := by
    have ht (k : ℕ) (hk : k ≤ D) : highProfile D f k = 0 := if_pos hk
    have hh := peak_high ha hb A L n hn (lowProfile D f) (highProfile D f) (z ∘ π)
      hL (fun i => hz (π i)) ht _ (Nat.lt_succ_self _)
    simpa only [he,corePowers,tracePower_reindex] using hh
  simp only [symPeak,coreAvg,hp,D,Finset.sum_mul,mul_assoc]

end Hopkins
