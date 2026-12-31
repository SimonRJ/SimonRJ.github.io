import Hopkins.TCCanonical

/-! # Exact rank and exponential normalisation for a balanced cell -/
noncomputable section
namespace Hopkins
open Filter Topology Set
open scoped ComplexConjugate

private theorem tc_normalize (J V r P T E H A : ℂ)
    (hr : r ≠ 0) (hP : P ≠ 0) :
    J * (P*T*H) / (V*r^4*(A*P/r^10*E)) =
      J/V*(T/E) * (1440*r^6*H) / (1440*A) := by
  by_cases hV : V = 0
  · simp [hV]
  by_cases hA : A = 0
  · simp [hA]
  by_cases hE : E = 0
  · simp [hE]
  field_simp
  ring

variable {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
  {u v t s : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}

theorem tcSpeeds_pos {g g' : ℂ → ℂ} {p p' : ℝ}
    (A : PeakWitness g p u a) (B : PeakWitness g' p' v b)
    (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) (ha : A.curve t = a)
    (hb : B.curve s = b) (i : Fin 8) : 0 < tcSpeeds A.curve B.curve t s i := by
  obtain ⟨ht₁,ht₂⟩ := A.peaks_of_value ht ha
  obtain ⟨hs₁,hs₂⟩ := B.peaks_of_value hs hb
  unfold tcSpeeds tcCenter tcPick
  apply norm_pos_iff.mpr
  by_cases hi : i.val < 2
  · simp only [if_pos hi]
    split
    · exact raw_tangent_ne_zero ht₁ (A.curve_spec.1.ne_zero (Ioo_subset_Icc_self ht))
    · exact raw_tangent_ne_zero ht₂ (A.curve_spec.1.ne_zero (by constructor <;> linarith [ht.1,ht.2]))
  · simp only [if_neg hi]
    split
    · exact raw_tangent_ne_zero hs₁ (B.curve_spec.1.ne_zero (Ioo_subset_Icc_self hs))
    · exact raw_tangent_ne_zero hs₂ (B.curve_spec.1.ne_zero (by constructor <;> linarith [hs.1,hs.2]))

namespace MovingSignData
variable [Palette]
variable (h : MovingSignData x q L j u v m f a b z w d)

def edges (t s : ℝ) (i : ℕ) (y : Fin 8 → ℝ) :=
  tcEdges h.left.curve h.right.curve t s a b (z i) (w i) (paperRank q L j (m i))
    (atLayout q L j (m i)).first (atLayout q L j (m i)).second (movingPhase q L j m f i) y

def residual (t s : ℝ) (i : ℕ) (y : Fin 8 → ℝ) :=
  (1440:ℂ) * (paperRank q L j (m i):ℂ)^6 * clusterResidual L (f i) (paperRank q L j (m i))
    (tcPoints h.left.curve h.right.curve t s a b (z i) (w i) (paperRank q L j (m i)) y)

theorem tc_rescaled_aux (c e : ℝ → ℂ) (t s : ℝ) (a b z w : ℂ) (A : Layout)
    (L : ℕ) (f : ℕ → ℕ) (hL : 3 ≤ L) (hr : 0 < A.H.length)
    (hz : z ≠ 0) (hw : w ≠ 0) (y : Fin 8 → ℝ) :
    let r := (A.H.length:ℝ)
    let G := columnPhase f r
    let W := tcCurves c e a b z w
    let Y := tcArgs c e t s r y
    let P := tcPoints c e t s a b z w r y
    let H := Real.exp (r*(2*cost G ((A.first:ℝ)/r) z+6*cost G ((A.second:ℝ)/r) w))
    let S := twoSixGaussian*r^(tailDegree A.first A.second L)/r^10*H
    contourJacobian W Y * tcIdeal A L f (contourNodes W Y) /
      (((∏ k, tcSpeeds c e t s k)*r^4*S:ℝ):ℂ) =
      tcEdges c e t s a b z w r A.first A.second G y *
        (1440 * (A.H.length:ℂ)^6 * clusterResidual L f r P) / (1440*(twoSixGaussian:ℂ)) := by
  dsimp only
  have hr' : 0 < (A.H.length:ℝ) := Nat.cast_pos.mpr hr
  have hrn : (A.H.length:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [tcEdges_eq _ _ _ _ _ _ _ _ _ _ _ (columnPhase f _) _ hr' hz hw
      (fun _ => phaseSeries_conj _ _),tcPoints_eq,tcIdeal_decompose _ _ hL]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast]
  exact tc_normalize _ _ _ _ _ _ _ _ hrn (pow_ne_zero _ hrn)

theorem rescaled_eq (hL : 3 ≤ L) (i : ℕ) (hr : 0 < paperRank q L j (m i))
    (hz : z i ≠ 0) (hw : w i ≠ 0) (t s : ℝ) (y : Fin 8 → ℝ) :
    h.rescaled t s tcCanonical (tcSpeeds h.left.curve h.right.curve t s) i y =
      h.edges t s i y * h.residual t s i y / (1440 * (twoSixGaussian:ℂ)) :=
  tc_rescaled_aux h.left.curve h.right.curve t s a b (z i) (w i)
    (atLayout q L j (m i)) L (f i) hL hr hz hw y
end MovingSignData
end Hopkins
