import Hopkins.TailSchurControl
import Hopkins.TCBoxDefs
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform collision control in each rescaled cell

The compact annular bound and the bound on the logarithmic Jacobian
control the speed of each moving path. A pair in the same cluster at
the same saddle has identical central parameters. The squared distance
of its nodes, multiplied by the rank, is bounded by a constant times
the squared radius in the rescaled parameters.
-/
noncomputable section
namespace Hopkins
open Finset Set Filter Topology

variable {C : Fin 8 → ℝ → ℂ} {A : Layout} {f : ℕ → ℕ} {t s a R D δ H ε r : ℝ}
  {p : Finset ℕ × Finset ℕ} {v x : Fin 8 → ℝ}

theorem TCCurveData.lipschitz (h : TCCurveData C A f t s a R D δ H)
    (i : Fin 8) {y z : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    ‖C i y - C i z‖ ≤ D * ‖twoPiI‖ * ‖y-z‖ := by
  have hd : ∀ w ∈ Icc (0:ℝ) 1, ‖derivWithin (C i) (Icc 0 1) w‖ ≤ D * ‖twoPiI‖ := by
    intro w hw
    have hJ : ‖logJac (C i) w‖ ≤ D :=
      (h.bound (fun _ => w) ⟨fun _ => hw.1,fun _ => hw.2⟩ i).2.2
    have he : derivWithin (C i) (Icc 0 1) w = logJac (C i) w * twoPiI * C i w := by
      rw [logJac,div_mul_cancel₀ _ twoPiI_ne,div_mul_cancel₀ _ ((h.path i).ne_zero hw)]
    rw [he,norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) ((h.path i).disk w hw).2.le).trans
      (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => ((h.smooth i).differentiableOn le_rfl w hw).hasDerivWithinAt) hd hz hy

def cellRadius (v x : Fin 8 → ℝ) := gaussianRadius (fun i => x i / v i)

theorem cellRadius_nonneg (v x : Fin 8 → ℝ) : 0 ≤ cellRadius v x := gaussian_radius_nonneg _

theorem cellRadius_bound (v x : Fin 8 → ℝ) (i j : Fin 8) :
    (x i / v i - x j / v j)^2 ≤ 4 * cellRadius v x := by
  have h (k : Fin 8) : (x k / v k)^2 ≤ cellRadius v x :=
    single_le_sum (f := fun k => (x k / v k)^2) (fun _ _ => sq_nonneg _) (mem_univ k)
  nlinarith [h i,h j,sq_nonneg (x i / v i + x j / v j)]

def collisionConstant (D : ℝ) := (D*‖twoPiI‖)^2 * 4

theorem collisionConstant_pos (hD : 0 < D) : 0 < collisionConstant D := by
  have h := norm_pos_iff.mpr twoPiI_ne
  unfold collisionConstant
  positivity

theorem TCCurveData.node_difference (h : TCCurveData C A f t s a R D δ H)
    (he : TCSeparated t s ε) (hr : 0 < r) (hx : x ∈ tcLocalBox ε v r)
    {i j : Fin 8} (hc : C i = C j) (ht : tcCenter t s p i = tcCenter t s p j) :
    let w := contourNodes C (tcLocalPoint t s p v r x)
    ‖(Real.sqrt r:ℂ)*((w i:ℂ)-w j)‖^2 ≤ collisionConstant D * cellRadius v x := by
  let y := tcLocalPoint t s p v r x
  have hy (k : Fin 8) : y k ∈ Icc (0:ℝ) 1 :=
    Ioo_subset_Icc_self (he.mem_cube (tcLocalPoint_mem t s p hx) k)
  have ht' : Real.sqrt r * (y i-y j) = x i / v i - x j / v j := by
    simp only [y,tcLocalPoint,ht,add_sub_add_left_eq_sub,← sub_div,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hr).ne']
  dsimp only
  rw [contourNodes,contourNodes,(h.path i).unit_eq (hy i),(h.path j).unit_eq (hy j),hc,
    norm_mul,Complex.norm_real]
  have h₁ := mul_le_mul_of_nonneg_left (h.lipschitz j (hy i) (hy j))
    (norm_nonneg (Real.sqrt r))
  rw [mul_left_comm,← norm_mul,ht'] at h₁
  refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_
  rw [mul_pow,Real.norm_eq_abs,sq_abs,collisionConstant,mul_assoc]
  exact mul_le_mul_of_nonneg_left (cellRadius_bound v x i j) (sq_nonneg _)

private theorem fin_castAdd_val (i : Fin 2) : (Fin.castAdd 6 i).val = i.val := rfl
private theorem fin_natAdd_val (i : Fin 6) : (Fin.natAdd 2 i).val = 2+i.val := rfl

theorem tcCenter_left (t s : ℝ) (p : Finset ℕ × Finset ℕ) (i : Fin 2) :
    tcCenter t s p (Fin.castAdd 6 i) = if i.val ∈ p.1 then t else 1-t := by
  simp only [tcCenter,tcUpper,tcPick,fin_castAdd_val,if_pos i.isLt]

theorem tcCenter_right (t s : ℝ) (p : Finset ℕ × Finset ℕ) (i : Fin 6) :
    tcCenter t s p (Fin.natAdd 2 i) = if i.val ∈ p.2 then s else 1-s := by
  have h : ¬ 2+i.val < 2 := by omega
  simp only [tcCenter,tcUpper,tcPick,fin_natAdd_val,if_neg h,Nat.add_sub_cancel_left]

theorem TCCurveData.collision_control {c d : ℝ → ℂ}
    (h : TCCurveData (tcPick c d) A f t s a R D δ H)
    (he : TCSeparated t s ε) (hr : 0 < r) (hx : x ∈ tcLocalBox ε v r)
    (p : Finset ℕ × Finset ℕ) :
    let w := contourNodes (tcPick c d) (tcLocalPoint t s p v r x)
    CollisionControl p.1 (Real.sqrt r) (fun i : Fin 2 => w (Fin.castAdd 6 i))
      (collisionConstant D) (cellRadius v x) ∧
    CollisionControl p.2 (Real.sqrt r) (fun i : Fin 6 => w (Fin.natAdd 2 i))
      (collisionConstant D) (cellRadius v x) := by
  constructor
  · rintro ⟨i,j⟩ hij
    have h' : i.val ∈ p.1 ↔ j.val ∈ p.1 := (mem_collisionPairs.mp hij).2
    apply h.node_difference he hr hx (p:=p) (i:=Fin.castAdd 6 i) (j:=Fin.castAdd 6 j)
    · simp only [tcPick,fin_castAdd_val,if_pos i.isLt,if_pos j.isLt]
    · simp only [tcCenter_left,h']
  · rintro ⟨i,j⟩ hij
    have h' : i.val ∈ p.2 ↔ j.val ∈ p.2 := (mem_collisionPairs.mp hij).2
    apply h.node_difference he hr hx (p:=p) (i:=Fin.natAdd 2 i) (j:=Fin.natAdd 2 j)
    · simp only [tcPick,fin_natAdd_val,if_neg (show ¬2+i.val < 2 by omega),
        if_neg (show ¬2+j.val < 2 by omega)]
    · simp only [tcCenter_right,h']

end Hopkins
