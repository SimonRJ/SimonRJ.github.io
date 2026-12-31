import Hopkins.Probability

/-! Fixed common parameters, chosen before the character-table degree. -/
namespace Hopkins
open MeasureTheory Filter Topology

theorem chebU_limit {u : ℕ → ℝ} {x : ℝ} (h : Tendsto u atTop (𝓝 x)) (k : ℕ) :
    Tendsto (fun n => chebU (u n) k) atTop (𝓝 (chebU x k)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [chebU]; exact tendsto_const_nhds
  | one => simp only [chebU]; exact tendsto_const_nhds.mul h
  | more k ih ih' =>
    simp only [chebU]
    exact ((tendsto_const_nhds.mul h).mul ih').sub ih

theorem cauchy_limit (f g : ℝ → ℕ → ℝ) {u : ℕ → ℝ} {x : ℝ}
    (hf : ∀ k, Tendsto (fun n => f (u n) k) atTop (𝓝 (f x k)))
    (hg : ∀ k, Tendsto (fun n => g (u n) k) atTop (𝓝 (g x k))) (k : ℕ) :
    Tendsto (fun n => cauchyCoeff (f (u n)) (g (u n)) k) atTop
      (𝓝 (cauchyCoeff (f x) (g x) k)) := by
  unfold cauchyCoeff
  exact tendsto_finset_sum _ (fun p _ => (hf p.1).mul (hg p.2))

theorem cube_limit {u : ℕ → ℝ} {x : ℝ} (h : Tendsto u atTop (𝓝 x)) (k : ℕ) :
    Tendsto (fun n => chebCube (u n) k) atTop (𝓝 (chebCube x k)) := by
  exact cauchy_limit chebU (fun t => cauchyCoeff (chebU t) (chebU t))
    (chebU_limit h) (cauchy_limit chebU chebU (chebU_limit h) (chebU_limit h)) k

/-- Separate the two ratios along two different sequences of saddle cosines. -/
theorem negative_persists {z : ℂ} {L : ℕ} (hg : Good z L)
    {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 z.re)) (hv : Tendsto v atTop (𝓝 z.re)) :
    ∀ᶠ j in atTop, chebU (u j) (L-1) * chebCube (v j) (L-3) < 0 :=
  ((chebU_limit hu (L-1)).mul (cube_limit hv (L-3))).eventually (gt_mem_nhds hg.2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- P q j ω u v says that the two perturbed admissible saddle pairs exist
with upper angles of cosines u and v. No location of a saddle needs to
be chosen measurably. -/
def Hit (P : ℕ → ℕ → Ω → ℝ → ℝ → Prop) (q L j : ℕ) : Set Ω :=
  {ω | ∃ u v, P q j ω u v ∧ chebU u (L-1) * chebCube v (L-3) < 0}

/-- Analytic input on the limiting random phase, needed for the selection step. -/
def SaddleInput (μ : Measure Ω) (P : ℕ → ℕ → Ω → ℝ → ℝ → Prop) : Prop :=
  (∀ q L j, MeasurableSet (Hit P q L j)) ∧
  ∀ᵐ ω ∂μ, ∀ᶠ q in atTop, ∃ z : ℂ, Nonresonant z ∧ ∃ u v : ℕ → ℝ,
     Tendsto u atTop (𝓝 z.re) ∧ Tendsto v atTop (𝓝 z.re) ∧
     ∀ᶠ j in atTop, P q j ω (u j) (v j)

/-- For every target strictly below one, a single q, L and j suffice. -/
theorem select_parameters {P : ℕ → ℕ → Ω → ℝ → ℝ → Prop} (h : SaddleInput μ P)
    (b : ℝ) (hb : b < 1) :
    ∃ q ≥ 1, ∃ L ≥ 3, ∃ j ≥ 2, b < μ.real (Hit P q L j) := by
  let S (q : ℕ) : Set Ω :=
    {ω | ∃ z : ℂ, Nonresonant z ∧ ∃ u v : ℕ → ℝ,
     Tendsto u atTop (𝓝 z.re) ∧ Tendsto v atTop (𝓝 z.re) ∧
     ∀ᶠ j in atTop, P q j ω (u j) (v j)}
  have h₀ : b < μ.real Set.univ := by rwa [measureReal_univ_eq_one]
  have hS : ∀ᶠ q in atTop, b < μ.real (S q) :=
    eventual_lower h₀ (h.2.mono (fun _ hw _ => hw))
  obtain ⟨q,hq,hqs⟩ := ((eventually_ge_atTop 1).and hS).exists
  let E (L : ℕ) := {ω | ∀ᶠ j in atTop, ω ∈ Hit P q L j}
  have hE (L : ℕ) : MeasurableSet (E L) := by
    have eq : E L = ⋃ N : ℕ, ⋂ j ≥ N, Hit P q L j := by
      ext ω
      simp only [E, Set.mem_setOf_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
    rw [eq]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => h.1 q L j
  have hgood : ∀ᵐ ω ∂μ, ω ∈ S q → ∃ z : ℂ, Nonresonant z ∧ ∀ L, Good z L → ω ∈ E L := by
    apply Filter.Eventually.of_forall
    rintro ω ⟨z,hz,u,v,hu,hv,hp⟩
    refine ⟨z,hz,?_⟩
    intro L hg
    exact (hp.and (negative_persists hg hu hv)).mono
      (fun j hj => ⟨u j,v j,hj.1,hj.2⟩)
  obtain ⟨L,hL,hLE⟩ := common_offset hE hqs hgood 3
  have hj : ∀ᶠ j in atTop, b < μ.real (Hit P q L j) :=
    eventual_lower hLE (Filter.Eventually.of_forall fun _ hω => hω)
  exact ⟨q,hq,L,hL,((eventually_ge_atTop 2).and hj).exists⟩

end Hopkins
