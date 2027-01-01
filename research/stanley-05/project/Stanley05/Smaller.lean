import Stanley05.Small
import Stanley05.Embed

/-!
# Smaller counterexamples to Stanley's Problem 5

Problem 5 asks for a partition into rank-two intervals whose lower ends form a
subcomplex. Two small complexes have no such partition:

* `small`: 8 vertices, 14 tetrahedra, 84 faces;
* `ball`: 9 vertices, 17 tetrahedra, 100 faces, realised in ℝ³ with straight
  tetrahedra.

Unlike Ω₃, both can be partitioned into rank-two intervals if the condition on
the lower ends is dropped. (That last remark is not proved here.)
-/

namespace Stanley05

/-- The complex with 8 vertices is 2-fold acyclic over every commutative ring, has
exactly 84 faces, and has no partition into rank-two intervals whose lower ends
form a subcomplex. -/
theorem small_counterexample (K : Type*) [CommRing K] :
    TwoFoldAcyclic K 8 small ∧ small.length = 14 ∧
      (∃ fs : Finset Face, fs.card = 84 ∧ ∀ F, F ∈ fs ↔ IsFace small F) ∧
      ∀ P, RankTwoPartition small P → ¬ ClosedBottoms P := by
  refine ⟨small_two_fold K, by decide +kernel, ⟨(smallF.map List.toFinset).toFinset, ?_, ?_⟩,
    small_no_closed_partition⟩
  · decide +kernel
  · intro F; rw [List.mem_toFinset, List.mem_map]; exact facesCheck_sound small_faces F

/-- The complex with 9 vertices has the same properties, with exactly 100 faces. In
addition its vertices can be placed in ℝ³ so that it becomes a geometric
simplicial complex: faces are spanned by affinely independent points, and two faces
meet exactly in the convex hull of their common vertices. -/
theorem ball_counterexample (K : Type*) [CommRing K] :
    TwoFoldAcyclic K 9 ball ∧ ball.length = 17 ∧
      (∃ fs : Finset Face, fs.card = 100 ∧ ∀ F, F ∈ fs ↔ IsFace ball F) ∧
      (∀ P, RankTwoPartition ball P → ¬ ClosedBottoms P) ∧
      ∃ p : ℕ → Fin 3 → ℝ,
        (∀ A, IsFace ball A → AffineIndependent ℝ (fun v : {v // v ∈ A} => p v)) ∧
        ∀ A B, IsFace ball A → IsFace ball B →
          convexHull ℝ (p '' (A : Set ℕ)) ∩ convexHull ℝ (p '' (B : Set ℕ)) =
            convexHull ℝ (p '' ((A ∩ B : Finset ℕ) : Set ℕ)) := by
  refine ⟨ball_two_fold K, by decide +kernel, ⟨(ballF.map List.toFinset).toFinset, ?_, ?_⟩,
    ball_no_closed_partition, pt, fun _ h => ball_indep h, fun _ _ h1 h2 => ball_inter h1 h2⟩
  · decide +kernel
  · intro F; rw [List.mem_toFinset, List.mem_map]; exact facesCheck_sound ball_faces F

/-- Problem 5 fails already for the complex with 84 faces. -/
theorem disproof_small (K : Type*) [CommRing K] : ¬ Problem5 K := by
  intro h
  obtain ⟨P, hP, hc⟩ := h 8 small small_range (small_two_fold K)
  exact small_no_closed_partition P hP hc

/-- Problem 5 fails already for a complex that sits in ℝ³. -/
theorem disproof_ball (K : Type*) [CommRing K] : ¬ Problem5 K := by
  intro h
  obtain ⟨P, hP, hc⟩ := h 9 ball ball_range (ball_two_fold K)
  exact ball_no_closed_partition P hP hc

#print axioms small_counterexample
#print axioms ball_counterexample
#print axioms disproof_small
#print axioms disproof_ball

end Stanley05
