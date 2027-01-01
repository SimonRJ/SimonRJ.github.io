import Stanley05.Missing

/-!
# A counterexample with 8 vertices and 84 faces

Fourteen tetrahedra on the vertices 0,…,7. This complex is not in the paper of
Doolittle and Goeckner; it was found by a computer search.
-/

namespace Stanley05

/-- The facets. -/
def smallL : List LFace := [[0, 1, 2, 3], [0, 1, 2, 6], [0, 1, 3, 7], [0, 1, 6, 7], [0, 2, 3,
    6], [0, 2, 5, 6], [0, 3, 4, 7], [0, 5, 6, 7], [1, 2, 3, 7], [1, 2, 4, 6], [1, 3, 5, 7], [1,
    5, 6, 7], [2, 3, 4, 6], [2, 3, 4, 7]]

/-- All 84 faces. -/
def smallF : List LFace := [[], [0], [1], [2], [3], [4], [5], [6], [7], [0, 1], [0, 2], [0, 3],
    [0, 4], [0, 5], [0, 6], [0, 7], [1, 2], [1, 3], [1, 4], [1, 5], [1, 6], [1, 7], [2, 3], [2,
    4], [2, 5], [2, 6], [2, 7], [3, 4], [3, 5], [3, 6], [3, 7], [4, 6], [4, 7], [5, 6], [5, 7],
    [6, 7], [0, 1, 2], [0, 1, 3], [0, 1, 6], [0, 1, 7], [0, 2, 3], [0, 2, 5], [0, 2, 6], [0, 3,
    4], [0, 3, 6], [0, 3, 7], [0, 4, 7], [0, 5, 6], [0, 5, 7], [0, 6, 7], [1, 2, 3], [1, 2, 4],
    [1, 2, 6], [1, 2, 7], [1, 3, 5], [1, 3, 7], [1, 4, 6], [1, 5, 6], [1, 5, 7], [1, 6, 7], [2,
    3, 4], [2, 3, 6], [2, 3, 7], [2, 4, 6], [2, 4, 7], [2, 5, 6], [3, 4, 6], [3, 4, 7], [3, 5,
    7], [5, 6, 7], [0, 1, 2, 3], [0, 1, 2, 6], [0, 1, 3, 7], [0, 1, 6, 7], [0, 2, 3, 6], [0, 2,
    5, 6], [0, 3, 4, 7], [0, 5, 6, 7], [1, 2, 3, 7], [1, 2, 4, 6], [1, 3, 5, 7], [1, 5, 6, 7],
    [2, 3, 4, 6], [2, 3, 4, 7]]

/-- A collapse of the complex to nothing. -/
def smallC : List (LFace × ℕ) := [([2, 5, 6], 0), ([0, 5, 6], 7), ([3, 5, 7], 1), ([2, 4, 7],
    3), ([0, 6, 7], 1), ([1, 5, 6], 7), ([2, 3, 7], 1), ([0, 3, 6], 2), ([0, 1, 7], 3), ([1, 4,
    6], 2), ([0, 2, 3], 1), ([3, 4, 7], 0), ([0, 2, 6], 1), ([2, 3, 4], 6), ([3, 5], 1), ([4,
    7], 0), ([1, 4], 2), ([0, 4], 3), ([3, 4], 6), ([3, 6], 2), ([2, 7], 1), ([4, 6], 2), ([2,
    5], 0), ([2, 3], 1), ([0, 2], 1), ([1, 2], 6), ([0, 5], 7), ([5, 6], 7), ([0, 7], 3), ([5,
    7], 1), ([3, 7], 1), ([0, 3], 1), ([1, 7], 6), ([1, 6], 0), ([5], 1), ([7], 6), ([3], 1),
    ([1], 0), ([4], 2), ([2], 6), ([6], 0), ([], 0)]

def smallLink0 : List LFace := [[], [1], [2], [3], [4], [5], [6], [7], [1, 2], [1, 3], [1, 6],
    [1, 7], [2, 3], [2, 5], [2, 6], [3, 4], [3, 6], [3, 7], [4, 7], [5, 6], [5, 7], [6, 7], [1,
    2, 3], [1, 2, 6], [1, 3, 7], [1, 6, 7], [2, 3, 6], [2, 5, 6], [3, 4, 7], [5, 6, 7]]

def smallLinkC0 : List (LFace × ℕ) := [([5, 7], 6), ([4, 7], 3), ([2, 5], 6), ([3, 6], 2), ([2,
    3], 1), ([3, 7], 1), ([2, 6], 1), ([1, 7], 6), ([2], 1), ([5], 6), ([7], 6), ([4], 3), ([6],
    1), ([3], 1), ([], 1)]

def smallLink1 : List LFace := [[], [0], [2], [3], [4], [5], [6], [7], [0, 2], [0, 3], [0, 6],
    [0, 7], [2, 3], [2, 4], [2, 6], [2, 7], [3, 5], [3, 7], [4, 6], [5, 6], [5, 7], [6, 7], [0,
    2, 3], [0, 2, 6], [0, 3, 7], [0, 6, 7], [2, 3, 7], [2, 4, 6], [3, 5, 7], [5, 6, 7]]

def smallLinkC1 : List (LFace × ℕ) := [([2, 4], 6), ([3, 5], 7), ([2, 6], 0), ([0, 6], 7), ([0,
    7], 3), ([2, 7], 3), ([5, 7], 6), ([0, 3], 2), ([5], 6), ([0], 2), ([4], 6), ([2], 3), ([6],
    7), ([3], 7), ([], 7)]

def smallLink2 : List LFace := [[], [0], [1], [3], [4], [5], [6], [7], [0, 1], [0, 3], [0, 5],
    [0, 6], [1, 3], [1, 4], [1, 6], [1, 7], [3, 4], [3, 6], [3, 7], [4, 6], [4, 7], [5, 6], [0,
    1, 3], [0, 1, 6], [0, 3, 6], [0, 5, 6], [1, 3, 7], [1, 4, 6], [3, 4, 6], [3, 4, 7]]

def smallLinkC2 : List (LFace × ℕ) := [([1, 4], 6), ([1, 7], 3), ([1, 3], 0), ([4, 6], 3), ([0,
    5], 6), ([0, 1], 6), ([4, 7], 3), ([0, 3], 6), ([7], 3), ([5], 6), ([1], 6), ([4], 3), ([3],
    6), ([6], 0), ([], 0)]

def smallLink3 : List LFace := [[], [0], [1], [2], [4], [5], [6], [7], [0, 1], [0, 2], [0, 4],
    [0, 6], [0, 7], [1, 2], [1, 5], [1, 7], [2, 4], [2, 6], [2, 7], [4, 6], [4, 7], [5, 7], [0,
    1, 2], [0, 1, 7], [0, 2, 6], [0, 4, 7], [1, 2, 7], [1, 5, 7], [2, 4, 6], [2, 4, 7]]

def smallLinkC3 : List (LFace × ℕ) := [([5, 7], 1), ([0, 6], 2), ([0, 2], 1), ([4, 6], 2), ([2,
    4], 7), ([4, 7], 0), ([0, 7], 1), ([2, 7], 1), ([7], 1), ([6], 2), ([5], 1), ([4], 0), ([0],
    1), ([2], 1), ([], 1)]

def smallLink4 : List LFace := [[], [0], [1], [2], [3], [6], [7], [0, 3], [0, 7], [1, 2], [1,
    6], [2, 3], [2, 6], [2, 7], [3, 6], [3, 7], [0, 3, 7], [1, 2, 6], [2, 3, 6], [2, 3, 7]]

def smallLinkC4 : List (LFace × ℕ) := [([0, 3], 7), ([2, 7], 3), ([3, 6], 2), ([2, 6], 1), ([0],
    7), ([6], 1), ([1], 2), ([7], 3), ([3], 2), ([], 2)]

def smallLink5 : List LFace := [[], [0], [1], [2], [3], [6], [7], [0, 2], [0, 6], [0, 7], [1,
    3], [1, 6], [1, 7], [2, 6], [3, 7], [6, 7], [0, 2, 6], [0, 6, 7], [1, 3, 7], [1, 6, 7]]

def smallLinkC5 : List (LFace × ℕ) := [([0, 7], 6), ([1, 3], 7), ([0, 6], 2), ([6, 7], 1), ([3],
    7), ([0], 2), ([2], 6), ([6], 1), ([7], 1), ([], 1)]

def smallLink6 : List LFace := [[], [0], [1], [2], [3], [4], [5], [7], [0, 1], [0, 2], [0, 3],
    [0, 5], [0, 7], [1, 2], [1, 4], [1, 5], [1, 7], [2, 3], [2, 4], [2, 5], [3, 4], [5, 7], [0,
    1, 2], [0, 1, 7], [0, 2, 3], [0, 2, 5], [0, 5, 7], [1, 2, 4], [1, 5, 7], [2, 3, 4]]

def smallLinkC6 : List (LFace × ℕ) := [([2, 5], 0), ([0, 5], 7), ([0, 3], 2), ([1, 5], 7), ([0,
    2], 1), ([1, 7], 0), ([3, 4], 2), ([1, 4], 2), ([4], 2), ([5], 7), ([7], 0), ([0], 1), ([1],
    2), ([3], 2), ([], 2)]

def smallLink7 : List LFace := [[], [0], [1], [2], [3], [4], [5], [6], [0, 1], [0, 3], [0, 4],
    [0, 5], [0, 6], [1, 2], [1, 3], [1, 5], [1, 6], [2, 3], [2, 4], [3, 4], [3, 5], [5, 6], [0,
    1, 3], [0, 1, 6], [0, 3, 4], [0, 5, 6], [1, 2, 3], [1, 3, 5], [1, 5, 6], [2, 3, 4]]

def smallLinkC7 : List (LFace × ℕ) := [([1, 2], 3), ([2, 4], 3), ([0, 4], 3), ([0, 5], 6), ([3,
    5], 1), ([1, 5], 6), ([0, 3], 1), ([1, 6], 0), ([2], 3), ([5], 6), ([6], 0), ([4], 3), ([3],
    1), ([0], 1), ([], 1)]

/-- The complex with 14 tetrahedra on 8 vertices. -/
def small : List Face := smallL.map List.toFinset

theorem small_range : ∀ G ∈ small, G ⊆ Finset.range 8 := by
  have h : smallL.all (fun g => g.all (fun x => decide (x < 8))) = true := by decide +kernel
  intro G hG
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hG
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  intro x hx
  simpa using h g hg x (List.mem_toFinset.mp hx)

theorem small_faces : facesCheck smallL smallF = true := by decide +kernel

theorem small_acyclic (K : Type*) [CommRing K] : Acyclic K 8 (IsFace small) :=
  acyclic_congr (facesCheck_sound small_faces)
    (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallC _ (by decide +kernel) (by decide +kernel))

theorem small_link_acyclic (K : Type*) [CommRing K] (v : ℕ) (hv : v < 8) :
    Acyclic K 8 (IsFace (link small v)) := by
  rw [small, link_map]
  interval_cases v
  · exact acyclic_congr (facesCheck_sound (fs := smallLink0) (by decide +kernel))
      (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallLinkC0 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := smallLink1) (by decide +kernel))
      (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallLinkC1 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := smallLink2) (by decide +kernel))
      (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallLinkC2 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := smallLink3) (by decide +kernel))
      (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallLinkC3 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := smallLink4) (by decide +kernel))
      (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallLinkC4 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := smallLink5) (by decide +kernel))
      (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallLinkC5 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := smallLink6) (by decide +kernel))
      (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallLinkC6 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := smallLink7) (by decide +kernel))
      (acyclic_of_validTo K 8 _ (acyclic_nil K 8) smallLinkC7 _ (by decide +kernel) (by decide +kernel))

/-- The complex is 2-fold acyclic over every commutative ring. -/
theorem small_two_fold (K : Type*) [CommRing K] : TwoFoldAcyclic K 8 small := by
  refine ⟨small_acyclic K, fun v hv => small_link_acyclic K v ?_⟩
  obtain ⟨G, hG, hvG⟩ := hv
  simpa using small_range G hG (hvG (Finset.mem_singleton_self v))

/-- No partition into rank-two intervals has lower ends forming a subcomplex. -/
theorem small_no_closed_partition : ∀ P, RankTwoPartition small P → ¬ ClosedBottoms P :=
  no_closed_partition _ ((isFace_iff smallL []).mpr (by decide +kernel))
    (emptyCheck_sound (N := 8) small_range (by decide +kernel))

/-- There are exactly 84 faces. -/
theorem small_face_count : smallF.length = 84 ∧ smallF.Nodup ∧
    ∀ F, (∃ l ∈ smallF, l.toFinset = F) ↔ IsFace small F :=
  ⟨by decide +kernel, by decide +kernel, facesCheck_sound small_faces⟩

end Stanley05
