import Hopkins.SmallLagrange
import Hopkins.SmallTaylor
import Hopkins.NoEscape

/-!
# Analytic propagation of flatness at a single small scale

Choose points on the alleged path at equally spaced distances from
the starting point. First approximate by a polynomial on the small
disk, then interpolate the polynomial using those points. No modulus
of continuity on the boundary is needed.
-/
namespace Hopkins
open Set Metric Filter Topology

private theorem norm_le_norm_sub_add (x y : ℂ) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa only [sub_add_cancel] using norm_add_le (x-y) y

private theorem radial_samples {p : ℝ → ℂ} {a b r : ℝ} {n : ℕ}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b))
    (hr : 0 < r) (he : r ≤ ‖p b - p a‖) (hn : 0 < n) :
    ∃ w : ℕ → ℂ, ∀ i ≤ n, (∃ t ∈ Icc a b, w i = p t) ∧
      ‖w i - p a‖ = (i:ℝ)*r/n ∧ ‖w i - p a‖ ≤ r := by
  have hd : ContinuousOn (fun t => ‖p t - p a‖) (Icc a b) :=
    (hp.sub continuousOn_const).norm
  have hh (i : ℕ) : ∃ t ∈ Icc a b, i ≤ n →
      ‖p t - p a‖ = (i:ℝ)*r/n ∧ ‖p t - p a‖ ≤ r := by
    by_cases hi : i ≤ n
    · have hl : (i:ℝ)*r/n ≤ r := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm r]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hr.le
      obtain ⟨t,ht,he'⟩ := intermediate_value_Icc hab hd
        (show (i:ℝ)*r/n ∈ Icc ‖p a-p a‖ ‖p b-p a‖ from
          ⟨by rw [sub_self,norm_zero]; positivity,hl.trans he⟩)
      exact ⟨t,ht,fun _ => ⟨he',he'.trans_le hl⟩⟩
    exact ⟨a,left_mem_Icc.mpr hab,fun h => (hi h).elim⟩
  choose f hf hf' using hh
  exact ⟨fun i => p (f i),fun i hi => ⟨⟨f i,hf i,rfl⟩,hf' i hi⟩⟩

theorem flat_interpolation {g : ℂ → ℂ} {p : ℝ → ℂ} {a b δ C K : ℝ} {n : ℕ}
    (ha : AnalyticOnNhd ℂ g (ball 0 1))
    (hK : 0 < K) (hb : ∀ z ∈ ball (0:ℂ) 1, ∀ w ∈ ball (0:ℂ) 1, ‖g z - g w‖ ≤ K)
    (hδ : 0 < δ) (hC : 0 < C) (hn : 0 < n)
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (hz : ‖p a‖ = 1-2*δ)
    (he : ‖p b - p a‖ = δ/8)
    (hflat : ∀ t ∈ Icc a b, ‖g (p t) - g (p a)‖ ≤ C*δ)
    (x : ℂ) (hx : ‖x-p a‖ ≤ δ/4096) :
    let e := 2*K*(1/2048:ℝ)^n
    ‖g x - g (p a)‖ ≤ e + (C*δ + e)*12^n := by
  let H := fun z => g z - g (p a)
  let e := 2*K*(1/2048:ℝ)^n
  have hsub : closedBall (p a) δ ⊆ ball (0:ℂ) 1 := by
    intro y hy
    have hd := mem_closedBall.mp hy
    rw [dist_eq_norm] at hd
    rw [mem_ball_zero_iff]
    exact (norm_le_norm_sub_add y (p a)).trans_lt (by linarith)
  have hH : AnalyticOnNhd ℂ H (closedBall (p a) δ) :=
    fun y hy => (ha y (hsub hy)).sub analyticAt_const
  obtain ⟨P,hP,happrox⟩ := small_taylor hδ hK hH
    (fun y hy => hb y (hsub hy) (p a) (hsub (mem_closedBall_self hδ.le))) n
  obtain ⟨w,hw⟩ := radial_samples hab hp (by positivity : 0 < δ/4096) (by linarith) hn
  have hpw (i : ℕ) (hi : i ≤ n) : ‖P.eval (w i)‖ ≤ C*δ + e := by
    obtain ⟨⟨t,ht,het⟩,_,hd⟩ := hw i hi
    have hwa := happrox (w i) (by rwa [mem_closedBall,dist_eq_norm])
    have hwt : ‖H (w i)‖ ≤ C*δ := by rw [het]; exact hflat _ ht
    have htri := norm_le_norm_sub_add (P.eval (w i)) (H (w i))
    rw [norm_sub_rev] at htri
    exact htri.trans ((add_le_add hwa hwt).trans_eq (add_comm _ _))
  have hL := small_lagrange hn (by positivity : 0 < δ/4096)
    (by unfold e; positivity : 0 ≤ C*δ + e) w (fun i hi => (hw i hi).2.1) P hP hpw x hx
  exact (norm_le_norm_sub_add (H x) (P.eval x)).trans (add_le_add
    (happrox _ (by rwa [mem_closedBall,dist_eq_norm])) hL)

end Hopkins
