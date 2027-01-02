import Kappa.Weights

/-!
# The factor of the root system in terms of the index of connection

The index of connection of a root system is the determinant of its Cartan matrix.  For a simple
root `α_s` let `Φ_s` be the root system whose diagram is the diagram of `Φ` without the node `s`.
Its Cartan matrix is the Cartan matrix of `Φ` without row and column `s`.  The result is

`κ(Φ) = max (1, max_s (2 - (|α|² / |α_s|²) * f(Φ) / f(Φ_s)))`

with a long root `α` and `f` the index of connection.
-/

namespace RootPolytopeProjections

open Module Set
open scoped BigOperators InnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq ι]

namespace EuclideanRootSystem

variable (Φ : EuclideanRootSystem ι E) (b : Φ.pairing.Base)

/-- The Cartan matrix `2 (α_s, α_t) / |α_t|²` of integers. -/
noncomputable def cartan : Matrix b.support b.support ℤ :=
  letI := Φ.isCrystallographic
  b.cartanMatrixIn ℤ

/-- The index of connection of `Φ`. -/
noncomputable def indexOfConnection : ℤ := (Φ.cartan b).det

/-- The index of connection of `Φ_s`: the Cartan matrix without row and column `s`. -/
noncomputable def deletedIndexOfConnection (s : b.support) : ℤ :=
  ((Φ.cartan b).submatrix (fun t : {t // t ≠ s} => (t : b.support))
    (fun t : {t // t ≠ s} => (t : b.support))).det

omit [Fintype ι] [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem cartan_apply (s t : b.support) : ((Φ.cartan b s t : ℤ) : ℝ) =
    2 * ⟪Φ.pairing.root s, Φ.pairing.root t⟫_ℝ / ‖Φ.pairing.root t‖ ^ 2 := by
  letI := Φ.isCrystallographic
  have hn : ((Φ.pairing.pairingIn ℤ s t : ℤ) : ℝ) = Φ.pairing.pairing s t := by
    simpa using Φ.pairing.algebraMap_pairingIn (S := ℤ) (s : ι) t
  obtain ⟨n, hn', h⟩ := Φ.exists_int_two_inner (s : ι) t
  have := (Φ.root_normSq_pos (t : ι)).ne'
  rw [h, hn', ← hn]
  change ((Φ.pairing.pairingIn ℤ s t : ℤ) : ℝ) = _
  rw [mul_div_assoc, div_self this, mul_one]

/-- The adjugate of a matrix has the principal minors on its diagonal. -/
theorem _root_.RootPolytopeProjections.adjugate_diag {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (s : n) : A.adjugate s s =
      (A.submatrix (fun t : {t // t ≠ s} => (t : n)) (fun t : {t // t ≠ s} => (t : n))).det := by
  rw [Matrix.adjugate_apply, Matrix.twoBlockTriangular_det _ (fun t => t ≠ s)]
  · have h1 : (Matrix.toSquareBlockProp (A.updateRow s (Pi.single s 1)) fun t => ¬t ≠ s).det = 1 := by
      letI : Unique {t : n // ¬t ≠ s} :=
        ⟨⟨⟨s, by simp⟩⟩, fun t => Subtype.ext (not_not.mp t.property)⟩
      rw [Matrix.det_unique]
      change A.updateRow s (Pi.single s 1) s s = 1
      simp
    rw [h1, mul_one]
    congr 1
    ext i j
    simp [Matrix.toSquareBlockProp, Matrix.updateRow_ne i.property]
  · intro i hi j hj
    rw [not_not.mp hi, Matrix.updateRow_self, Pi.single_eq_of_ne hj]

/-- `2 |ω_s|² / |α_s|² = f(Φ_s) / f(Φ)`, and both indices are not zero. -/
theorem weight_normSq_eq_index (s : b.support) :
    Φ.indexOfConnection b ≠ 0 ∧ Φ.deletedIndexOfConnection b s ≠ 0 ∧
    2 * ‖Φ.fundamentalWeight b s‖ ^ 2 / ‖Φ.pairing.root s‖ ^ 2 =
      (Φ.deletedIndexOfConnection b s : ℝ) / Φ.indexOfConnection b := by
  let C : Matrix b.support b.support ℝ := (Φ.cartan b).map (Int.cast : ℤ → ℝ)
  let D : Matrix b.support b.support ℝ :=
    Matrix.of fun s t => ⟪Φ.fundamentalWeight b s, Φ.simpleRootDualBasis b t⟫_ℝ
  have hDC : D * C = 1 := by
    ext s t
    rw [Matrix.mul_apply]
    have h1 : ∑ r, D s r * C r t = 2 * ⟪Φ.fundamentalWeight b s, Φ.pairing.root t⟫_ℝ /
        ‖Φ.pairing.root (t : ι)‖ ^ 2 := by
      conv_rhs => rw [← Φ.sum_inner_dual_smul_root b (Φ.fundamentalWeight b s), sum_inner,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      change ⟪Φ.fundamentalWeight b s, Φ.simpleRootDualBasis b r⟫_ℝ *
        ((Φ.cartan b r t : ℤ) : ℝ) = _
      rw [Φ.cartan_apply b, real_inner_smul_left]
      ring
    have hpos := Φ.root_normSq_pos (t : ι)
    rw [h1, real_inner_comm, Φ.inner_weight_root b s t, Matrix.one_apply]
    by_cases hst : t = s
    · rw [if_pos hst, if_pos hst.symm, ← hst, mul_div_cancel₀ _ two_ne_zero, div_self hpos.ne']
    · rw [if_neg hst, if_neg (Ne.symm hst)]; simp
  have hdetC : C.det = (Φ.indexOfConnection b : ℝ) := by
    change ((Φ.cartan b).map (Int.cast : ℤ → ℝ)).det = _
    unfold EuclideanRootSystem.indexOfConnection
    rw [Int.cast_det]
  have hdetS : (C.submatrix (fun t : {t // t ≠ s} => (t : b.support))
      (fun t : {t // t ≠ s} => (t : b.support))).det = (Φ.deletedIndexOfConnection b s : ℝ) := by
    unfold EuclideanRootSystem.deletedIndexOfConnection
    rw [Int.cast_det]; rfl
  have hprod : D.det * C.det = 1 := by rw [← Matrix.det_mul, hDC, Matrix.det_one]
  have hC0 : C.det ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hD : C.det * D s s = C.adjugate s s := by
    have h2 : C.det • D = C.adjugate := by
      calc C.det • D = D * (C * C.adjugate) := by
            rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
        _ = C.adjugate := by rw [← Matrix.mul_assoc, hDC, Matrix.one_mul]
    have := congrFun (congrFun h2 s) s
    simpa using this
  have hpos := Φ.root_normSq_pos (s : ι)
  have hDs : D s s = 2 * ‖Φ.fundamentalWeight b s‖ ^ 2 / ‖Φ.pairing.root (s : ι)‖ ^ 2 := by
    change ⟪Φ.fundamentalWeight b s, Φ.simpleRootDualBasis b s⟫_ℝ = _
    have := Φ.inner_weight_eq b (Φ.fundamentalWeight b s) s
    rw [real_inner_self_eq_norm_sq] at this
    rw [this, eq_div_iff hpos.ne']; ring
  have hw := Φ.weight_normSq_pos b s
  have hDpos : 0 < D s s := by rw [hDs]; positivity
  rw [adjugate_diag, hdetS, hdetC] at hD
  rw [hdetC] at hC0
  refine ⟨by exact_mod_cast hC0, ?_, ?_⟩
  · intro h0
    rw [h0] at hD
    push_cast at hD
    rcases mul_eq_zero.mp hD with h1 | h1
    · exact hC0 h1
    · linarith
  · rw [← hDs, eq_div_iff hC0, mul_comm]; exact hD

/-- The two forms of the distance term agree. -/
theorem weight_term_eq_index (i : ι) (s : b.support) :
    ‖Φ.pairing.root i‖ ^ 2 / (2 * ‖Φ.fundamentalWeight b s‖ ^ 2) =
      ‖Φ.pairing.root i‖ ^ 2 / ‖Φ.pairing.root s‖ ^ 2 *
        ((Φ.indexOfConnection b : ℝ) / Φ.deletedIndexOfConnection b s) := by
  obtain ⟨h1, h2, h3⟩ := Φ.weight_normSq_eq_index b s
  have h1' : (Φ.indexOfConnection b : ℝ) ≠ 0 := by exact_mod_cast h1
  have h2' : (Φ.deletedIndexOfConnection b s : ℝ) ≠ 0 := by exact_mod_cast h2
  have hs := (Φ.root_normSq_pos (s : ι)).ne'
  have hw := (Φ.weight_normSq_pos b s).ne'
  rw [div_eq_div_iff hs h1'] at h3
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (mul_ne_zero hs h2')]
  linear_combination (-‖Φ.pairing.root i‖ ^ 2) * h3

/-- **The factor of a slice and the index of connection.** -/
theorem kappaSlice_deletedSubspace_index [Nonempty ι] [Φ.pairing.IsIrreducible] {i : ι}
    (hi : Φ.IsLong i) (s : b.support) (hU : Φ.deletedSubspace b s ≠ ⊥) :
    Φ.kappaSlice (Φ.deletedSubspace b s) (Φ.isRootSpanned_deletedSubspace b s) =
      max 1 (2 - ‖Φ.pairing.root i‖ ^ 2 / ‖Φ.pairing.root s‖ ^ 2 *
        ((Φ.indexOfConnection b : ℝ) / Φ.deletedIndexOfConnection b s)) := by
  rw [Φ.kappaSlice_deletedSubspace b hi s hU, Φ.weight_term_eq_index b i s]

/-- **The factor and the index of connection.** With a long root `α`, `κ(Φ)` is the largest of `1`
and the numbers `2 - (|α|² / |α_s|²) * f(Φ) / f(Φ_s)`. -/
theorem kappa_isGreatest_index [Nonempty ι] [Φ.pairing.IsIrreducible] {i : ι}
    (hi : Φ.IsLong i) :
    IsGreatest ({1} ∪ Set.range fun s : b.support =>
      2 - ‖Φ.pairing.root i‖ ^ 2 / ‖Φ.pairing.root s‖ ^ 2 *
        ((Φ.indexOfConnection b : ℝ) / Φ.deletedIndexOfConnection b s)) Φ.kappa := by
  have h := (Φ.kappa_isGreatest_weights b hi).1
  simpa only [Φ.weight_term_eq_index b i] using h

end EuclideanRootSystem

end RootPolytopeProjections
