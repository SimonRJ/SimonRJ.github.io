import Hopkins.Rectangles
import Hopkins.Tests

/-!
# Boolean combinations of finite threshold tests

A test splits an event into two disjoint pieces. The piece where the test
fails is obtained by subtraction, so convergence on all finite intersections
suffices even when different tests refer to the same coordinate.
-/

namespace Hopkins
open MeasureTheory Filter Topology

private theorem columnMass_split (n : ℕ) (A B : (ℕ → ℕ) → Prop) :
    columnMass n (fun f => A f ∧ ¬ B f) + columnMass n (fun f => A f ∧ B f) =
      columnMass n A := by
  symm
  apply sub_eq_iff_eq_add.mp
  rw [columnMass_sub n (fun _ h => h.1)]
  apply columnMass_congr
  intro f
  exact ⟨fun h => ⟨h.1, fun b => h.2 ⟨h.1, b⟩⟩, fun h => ⟨h.1, fun b => h.2 b.2⟩⟩

/-- Split the target event at one test. On either side only the values of
the corresponding branch on that side matter. -/
private theorem split_event (t : Test) (A B C : (ℕ → ℝ) → Prop)
    (hB : ∀ x, ¬ Pass x t → (A x ↔ B x)) (hC : ∀ x, Pass x t → (A x ↔ C x))
    (F : ((ℕ → ℝ) → Prop) → ℝ)
    (hf : ∀ D, F (fun x => D x ∧ ¬ Pass x t) + F (fun x => D x ∧ Pass x t) = F D) :
    F A = (F B - F (fun x => B x ∧ Pass x t)) + F (fun x => C x ∧ Pass x t) := by
  have hb : (fun x => A x ∧ ¬ Pass x t) = (fun x => B x ∧ ¬ Pass x t) := by
    funext x
    exact propext ⟨fun h => ⟨(hB x h.2).mp h.1,h.2⟩, fun h => ⟨(hB x h.2).mpr h.1,h.2⟩⟩
  have hc : (fun x => A x ∧ Pass x t) = (fun x => C x ∧ Pass x t) := by
    funext x
    exact propext ⟨fun h => ⟨(hC x h.2).mp h.1,h.2⟩, fun h => ⟨(hC x h.2).mpr h.1,h.2⟩⟩
  rw [← hf A, hb, hc, sub_eq_iff_eq_add.mpr (hf B).symm]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α : ℝ} {X : Ω → ℕ → ℝ}

/-- Convergence for every event whose truth is determined by a finite list
of rational threshold comparisons. The determining comparisons need not be
independent under either law. -/
theorem boolean_limit (hm : ∀ t : Test, MeasurableSet {ω | Pass (X ω) t})
    (hall : ∀ s : Finset Test,
      Tendsto (fun n => columnMass n (fun f => ∀ t ∈ s, Pass (normalized α n f) t))
        atTop (𝓝 (μ.real {ω | ∀ t ∈ s, Pass (X ω) t})))
    (s : Finset Test) (P : (ℕ → ℝ) → Prop)
    (hP : ∀ x y, (∀ t ∈ s, Pass x t ↔ Pass y t) → P x → P y) :
    Tendsto (fun n => columnMass n (fun f => P (normalized α n f)))
      atTop (𝓝 (μ.real {ω | P (X ω)})) := by
  classical
  let E (r : Finset Test) (Q : (ℕ → ℝ) → Prop) (x : ℕ → ℝ) :=
    Q x ∧ ∀ u ∈ r, Pass x u
  let M (Q : (ℕ → ℝ) → Prop) := μ.real {ω | Q (X ω)}
  let N (n : ℕ) (Q : (ℕ → ℝ) → Prop) := columnMass n (fun f => Q (normalized α n f))
  suffices main : ∀ r : Finset Test, Tendsto (fun n => N n (E r P)) atTop (𝓝 (M (E r P))) by
    simpa [M, N, E] using main ∅
  induction s using Finset.induction_on generalizing P with
  | empty =>
    intro r
    by_cases h : ∃ x, P x
    · obtain ⟨x,hx⟩ := h
      have he : E r P = (fun y => ∀ t ∈ r, Pass y t) := by
        funext y
        exact propext ⟨And.right, fun hy => ⟨hP x y (by simp) hx,hy⟩⟩
      rw [he]
      exact hall r
    · have he : E r P = (fun _ => False) := by
        funext y
        exact propext ⟨fun hy => h ⟨y,hy.1⟩, False.elim⟩
      rw [he]
      simp [M, N, columnMass]
  | @insert t s _ ih =>
    intro r
    -- A branch only requires a witness for the tests still under consideration.
    let branch (b : Prop) (x : ℕ → ℝ) :=
      ∃ y, (Pass y t ↔ b) ∧ (∀ u ∈ s, Pass x u ↔ Pass y u) ∧ P y
    have hb (b : Prop) (x y : ℕ → ℝ) (h : ∀ u ∈ s, Pass x u ↔ Pass y u) :
        branch b x → branch b y := by
      rintro ⟨z,hz,hu,hp⟩
      exact ⟨z,hz,fun u hu' => (h u hu').symm.trans (hu u hu'),hp⟩
    have he (b : Prop) (x : ℕ → ℝ) (h : Pass x t ↔ b) :
        E r P x ↔ E r (branch b) x := by
      refine and_congr_left' ?_
      constructor
      · exact fun hp => ⟨x,h,fun _ _ => Iff.rfl,hp⟩
      · rintro ⟨y,hy,hu,hp⟩
        apply hP y x _ hp
        exact (Finset.forall_mem_insert _ _ _).mpr ⟨hy.trans h.symm,fun u i => (hu u i).symm⟩
    have hsplit := split_event t (E r P) (E r (branch False)) (E r (branch True))
      (fun x h => he False x (iff_false_intro h)) (fun x h => he True x (iff_true_intro h))
    have hinsert (Q : (ℕ → ℝ) → Prop) :
        E (insert t r) Q = (fun x => E r Q x ∧ Pass x t) := by
      funext x
      simp only [E, Finset.forall_mem_insert, and_assoc, and_left_comm, and_comm]
    have hlim := ((ih (branch False) (hb False) r).sub
      (ih (branch False) (hb False) (insert t r))).add
      (ih (branch True) (hb True) (insert t r))
    simp only [hinsert] at hlim
    rw [hsplit M (fun D => measureReal_diff_add_inter (μ := μ) (s := {ω | D (X ω)}) (hm t))]
    apply hlim.congr'
    filter_upwards with n
    exact (hsplit (N n) (fun D => columnMass_split n
      (fun f => D (normalized α n f)) (fun f => Pass (normalized α n f) t))).symm

end Hopkins
