import Stanley05.Core

/-!
# A simple obstruction: every edge lies in an empty triangle

Suppose that for every edge `uv` of a complex there is a vertex `x` such that `xu`
and `xv` are edges but `xuv` is not a face. Then the complex has no partition into
rank-two intervals whose lower ends form a subcomplex.

Proof. The interval that contains `∅` is `[∅, uv]` for an edge `uv`. So `u` and `v` are
not lower ends, and since the lower ends form a subcomplex, no lower end contains `u`
or `v`. Take `x` for this edge. The edge `xu` lies in an interval whose lower end is
contained in `xu`, does not contain `u` and is not empty, so it is `{x}`. The same
holds for `xv`. Only one interval has the lower end `{x}`, so its upper end contains
`x`, `u` and `v`. Hence `xuv` is a face, a contradiction.
-/

namespace Stanley05
open Finset

/-- The lower ends of the intervals of `P` form a subcomplex. -/
def ClosedBottoms (P : List (Face × Face)) : Prop := ∀ I ∈ P, ∀ F ⊆ I.1, ∃ J ∈ P, J.1 = F

/-- Every edge `uv` has a vertex `x` joined to `u` and to `v` such that `xuv` is not a face. -/
def EdgesInEmptyTriangles (facets : List Face) : Prop :=
  ∀ u v, u ≠ v → IsFace facets {u, v} → ∃ x, x ≠ u ∧ x ≠ v ∧
    IsFace facets {x, u} ∧ IsFace facets {x, v} ∧ ¬ IsFace facets {x, u, v}

theorem countP_one_unique {α : Type*} {p : α → Bool} {P : List α} (h : P.countP p = 1)
    {I J : α} (hI : I ∈ P) (hJ : J ∈ P) (pI : p I = true) (pJ : p J = true) : I = J := by
  rw [List.countP_eq_length_filter] at h
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
  have h1 := List.mem_filter.mpr ⟨hI, pI⟩
  have h2 := List.mem_filter.mpr ⟨hJ, pJ⟩
  rw [hx, List.mem_singleton] at h1 h2
  rw [h1, h2]

theorem no_closed_partition (facets : List Face) (h0 : IsFace facets ∅)
    (h : EdgesInEmptyTriangles facets) :
    ∀ P, RankTwoPartition facets P → ¬ ClosedBottoms P := by
  rintro P ⟨hI, hcov⟩ hcl
  have cover : ∀ H, IsFace facets H → ∃ I ∈ P, I.1 ⊆ H ∧ H ⊆ I.2 := by
    intro H hH
    have h1 : 0 < P.countP (fun I => decide (I.1 ⊆ H ∧ H ⊆ I.2)) := by
      rw [hcov H hH]; exact one_pos
    obtain ⟨I, hIP, hp⟩ := List.countP_pos_iff.mp h1
    exact ⟨I, hIP, of_decide_eq_true hp⟩
  have uniq : ∀ {I J H}, I ∈ P → J ∈ P → IsFace facets H → I.1 ⊆ H → H ⊆ I.2 →
      J.1 ⊆ H → H ⊆ J.2 → I = J := fun h1 h2 h3 a b c d =>
    countP_one_unique (hcov _ h3) h1 h2 (by simp [a, b]) (by simp [c, d])
  have down : ∀ {F G}, IsFace facets G → F ⊆ G → IsFace facets F :=
    fun ⟨G, h1, h2⟩ h3 => ⟨G, h1, h3.trans h2⟩
  -- the interval of the empty face
  obtain ⟨I0, m0, e0, _⟩ := cover ∅ h0
  have e0' : I0.1 = ∅ := Finset.subset_empty.mp e0
  obtain ⟨_, c0, f0⟩ := hI I0 m0
  rw [e0', Finset.card_empty] at c0
  obtain ⟨u, v, huv, e2⟩ := Finset.card_eq_two.mp c0
  obtain ⟨x, hxu, hxv, hxuF, hxvF, hno⟩ := h u v huv (e2 ▸ f0)
  -- a lower end that is not empty and lies in `{x, w}` with `w = u` or `w = v` is `{x}`
  have low : ∀ w, w ∈ I0.2 → x ≠ w → IsFace facets {x, w} → ∃ J ∈ P, J.1 = {x} ∧ {x, w} ⊆ J.2 := by
    intro w hw hxw hF
    obtain ⟨J, mJ, j1, j2⟩ := cover _ hF
    have hwJ : w ∉ J.1 := by
      intro hc
      obtain ⟨K, mK, eK⟩ := hcl J mJ {w} (Finset.singleton_subset_iff.mpr hc)
      have : K = I0 := uniq mK m0 (down f0 (Finset.singleton_subset_iff.mpr hw)) eK.le
        (eK ▸ (hI K mK).1) (by rw [e0']; exact Finset.empty_subset _)
        (Finset.singleton_subset_iff.mpr hw)
      rw [this, e0'] at eK
      exact Finset.singleton_ne_empty w eK.symm
    have hsub : J.1 ⊆ {x} := by
      intro y hy
      rcases Finset.mem_insert.mp (j1 hy) with h1 | h1
      · exact Finset.mem_singleton.mpr h1
      · rw [Finset.mem_singleton.mp h1] at hy; exact absurd hy hwJ
    rcases Finset.subset_singleton_iff.mp hsub with h1 | h1
    · have : J = I0 := uniq mJ m0 h0 h1.le (Finset.empty_subset _) e0'.le (Finset.empty_subset _)
      have hx : x ∈ I0.2 := this ▸ j2 (Finset.mem_insert_self _ _)
      rw [e2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · exact absurd h hxu
      · exact absurd h hxv
    · exact ⟨J, mJ, h1, j2⟩
  obtain ⟨J, mJ, eJ, sJ⟩ := low u (by rw [e2]; simp) hxu hxuF
  obtain ⟨K, mK, eK, sK⟩ := low v (by rw [e2]; simp) hxv hxvF
  have hx1 : ({x} : Face) ⊆ J.2 := eJ ▸ (hI J mJ).1
  have hx2 : ({x} : Face) ⊆ K.2 := eK ▸ (hI K mK).1
  have : K = J := uniq mK mJ (down hxuF (by simp)) eK.le hx2 eJ.le hx1
  subst this
  refine hno (down (hI K mK).2.2 ?_)
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact hx1 (Finset.mem_singleton_self _)
  · exact sJ (by simp)
  · exact sK (by simp)

/-! ## The test on lists -/

/-- For all `u ≠ v` below `N` that are joined by an edge, some `x` works. -/
def emptyCheck (N : ℕ) (gs : List LFace) : Bool :=
  (List.range N).all fun u => (List.range N).all fun v =>
    u == v || !inSomeFacet gs [u, v] || (List.range N).any fun x =>
      x != u && x != v && inSomeFacet gs [x, u] && inSomeFacet gs [x, v] &&
      !inSomeFacet gs [x, u, v]

theorem isFace_iff (gs : List LFace) (l : LFace) :
    IsFace (gs.map List.toFinset) l.toFinset ↔ inSomeFacet gs l = true := by
  simp only [IsFace, inSomeFacet, List.any_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_map]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩; exact ⟨g, hg, toFinset_subset_iff.mp h⟩
  · rintro ⟨g, hg, h⟩; exact ⟨_, ⟨g, hg, rfl⟩, toFinset_subset_iff.mpr h⟩

theorem emptyCheck_sound {N : ℕ} {gs : List LFace}
    (hN : ∀ G ∈ gs.map List.toFinset, G ⊆ Finset.range N) (h : emptyCheck N gs = true) :
    EdgesInEmptyTriangles (gs.map List.toFinset) := by
  intro u v huv hF
  have hlt : ∀ w ∈ ({u, v} : Face), w < N := by
    obtain ⟨G, hG, hs⟩ := hF
    exact fun w hw => Finset.mem_range.mp (hN G hG (hs hw))
  have e1 : ∀ a b : ℕ, ({a, b} : Face) = [a, b].toFinset := by intro a b; ext; simp
  have e2 : ∀ a b c : ℕ, ({a, b, c} : Face) = [a, b, c].toFinset := by intro a b c; ext; simp
  simp only [emptyCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  rcases h u (hlt u (by simp)) v (hlt v (by simp)) with (h1 | h1) | ⟨x, _, ⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  · exact absurd h1 huv
  · rw [e1, isFace_iff, h1] at hF; exact absurd hF (by decide)
  · refine ⟨x, a, b, ?_, ?_, ?_⟩
    · rw [e1, isFace_iff]; exact c
    · rw [e1, isFace_iff]; exact d
    · rw [e2, isFace_iff, e]; decide

end Stanley05
