import Hopkins.TailSchurGaussian

/-!
# Quantitative local bound for the full contour integrand

This estimate uses the true averaged tail and includes all eight
Jacobians, moving base lengths, and the mixed coupling.
-/
noncomputable section
namespace Hopkins
open Finset Set

variable {t s ε a R D δ H F : ℝ} {L : ℕ} {p : Finset ℕ × Finset ℕ}

theorem tcIdeal_cluster_norm (A : Layout) (hL : 3 ≤ L) (hr : 0 < A.H.length)
    (f : ℕ → ℕ) (w : Fin 8 → ℂˣ) :
    ‖tcIdeal A L f w‖ = (A.H.length:ℝ)^tailDegree A.first A.second L *
      (‖clusterResidual L f A.H.length w‖ *
        Real.exp ((A.H.length:ℝ)*tcPhaseCost A.first A.second f A.H.length w)) := by
  rw [tcIdeal,norm_mul,norm_pow,Complex.norm_natCast,tcMain,tcPrincipal,
    tc_phase_envelope _ _ _ hL _ (Nat.cast_pos.mpr hr),Real.exp_add,
    clusterResidual,norm_mul,Complex.norm_exp]
  ring

theorem tcCell_integrand_estimate (p : Finset ℕ × Finset ℕ)
    (hL : 3 ≤ L) (ha : a < 1) (hR : 0 < R) (hD : 0 < D) (F : ℝ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {c d : ℝ → ℂ} {A : Layout} {f : ℕ → ℕ} {t s ε δ H : ℝ} {v x : Fin 8 → ℝ},
    TCCurveData (tcPick c d) A f t s a R D δ H → TCSeparated t s ε → 0 < A.H.length →
    (∀ k, (f k:ℝ) / (A.H.length:ℝ)^2 ≤ F) → x ∈ tcLocalBox ε v A.H.length →
    let y := tcLocalPoint t s p v A.H.length x
    (A.H.length:ℝ)^collisionPower p *
      ‖contourJacobian (tcPick c d) y * tcIdeal A L f (contourNodes (tcPick c d) y)‖ ≤
    K * cellDensity δ (collisionPower p) v x * (A.H.length:ℝ)^tailDegree A.first A.second L *
      Real.exp ((A.H.length:ℝ)*H) := by
  obtain ⟨M,hM,hM'⟩ := clusterResidual_bound L p ha hR (collisionConstant_pos hD) F
  refine ⟨D^8*M,by positivity,?_⟩
  intro c d A f t s ε δ H v x h he hr hf hx
  let r := (A.H.length:ℝ)
  have hr' : 0 < r := Nat.cast_pos.mpr hr
  let y := tcLocalPoint t s p v r x
  let C := tcPick c d
  let w := contourNodes C y
  let U := fun i : Fin 2 => w (Fin.castAdd 6 i)
  let V := fun i : Fin 6 => w (Fin.natAdd 2 i)
  have hy : y ∈ Icc (0:Fin 8 → ℝ) 1 := he.mem_Icc (tcLocalPoint_mem t s p hx)
  have hw : Fin.append U V = w := by
    funext i
    refine Fin.addCases (m:=2) (n:=6) (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  have hJ : ‖contourJacobian C y‖ ≤ D^8 := by
    rw [contourJacobian,norm_prod]
    refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => (h.bound y hy k).2.2)).trans_eq ?_
    rw [prod_const,card_fin]
  have hc := h.collision_control he hr' hx p
  have hB := hM' f r U V (Real.sqrt r) (cellRadius v x) (cellRadius_nonneg _ _) hf
    (by rw [hw]; exact fun k => (h.bound y hy k).1)
    (by rw [hw]; exact fun k => (h.bound y hy k).2.1) hc.1 hc.2
  rw [hw,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hr'.le] at hB
  have hE : Real.exp (r * tcPhaseCost A.first A.second f r w) ≤
      Real.exp (-δ * cellRadius v x) * Real.exp (r * H) := by
    rw [← Real.exp_add,Real.exp_le_exp,← he.dist_times_rank p hr' hx]
    refine (mul_le_mul_of_nonneg_left (h.quad y hy) hr'.le).trans_eq ?_
    dsimp only [y]
    ring
  change r^collisionPower p * ‖contourJacobian C y * tcIdeal A L f w‖ ≤ _
  rw [norm_mul,tcIdeal_cluster_norm _ hL hr]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right hJ
      (pow_nonneg hr'.le (tailDegree A.first A.second L)))
    (mul_le_mul hB hE (Real.exp_pos _).le ((by have := cellRadius_nonneg v x; positivity)))
    (by positivity) (by positivity)
  unfold cellDensity
  dsimp only [r] at hh ⊢
  convert hh using 1 <;> ring

end Hopkins
