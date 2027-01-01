import Stanley05.Missing

/-!
# A counterexample that is a ball in ℝ³: the combinatorial part

Seventeen tetrahedra on the vertices 0,…,8. `Embed.lean` places it in ℝ³.
-/

namespace Stanley05

/-- The facets. -/
def ballL : List LFace := [[0, 1, 5, 7], [0, 3, 5, 8], [0, 4, 7, 8], [0, 5, 7, 8], [1, 2, 6, 8],
    [1, 2, 7, 8], [1, 5, 6, 8], [1, 5, 7, 8], [2, 3, 4, 7], [2, 3, 5, 6], [2, 3, 6, 7], [2, 6,
    7, 8], [3, 4, 5, 6], [3, 4, 5, 8], [3, 4, 6, 7], [4, 5, 6, 8], [4, 6, 7, 8]]

/-- All 100 faces. -/
def ballF : List LFace := [[], [0], [1], [2], [3], [4], [5], [6], [7], [8], [0, 1], [0, 3], [0,
    4], [0, 5], [0, 7], [0, 8], [1, 2], [1, 5], [1, 6], [1, 7], [1, 8], [2, 3], [2, 4], [2, 5],
    [2, 6], [2, 7], [2, 8], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [4, 5], [4, 6], [4, 7], [4,
    8], [5, 6], [5, 7], [5, 8], [6, 7], [6, 8], [7, 8], [0, 1, 5], [0, 1, 7], [0, 3, 5], [0, 3,
    8], [0, 4, 7], [0, 4, 8], [0, 5, 7], [0, 5, 8], [0, 7, 8], [1, 2, 6], [1, 2, 7], [1, 2, 8],
    [1, 5, 6], [1, 5, 7], [1, 5, 8], [1, 6, 8], [1, 7, 8], [2, 3, 4], [2, 3, 5], [2, 3, 6], [2,
    3, 7], [2, 4, 7], [2, 5, 6], [2, 6, 7], [2, 6, 8], [2, 7, 8], [3, 4, 5], [3, 4, 6], [3, 4,
    7], [3, 4, 8], [3, 5, 6], [3, 5, 8], [3, 6, 7], [4, 5, 6], [4, 5, 8], [4, 6, 7], [4, 6, 8],
    [4, 7, 8], [5, 6, 8], [5, 7, 8], [6, 7, 8], [0, 1, 5, 7], [0, 3, 5, 8], [0, 4, 7, 8], [0, 5,
    7, 8], [1, 2, 6, 8], [1, 2, 7, 8], [1, 5, 6, 8], [1, 5, 7, 8], [2, 3, 4, 7], [2, 3, 5, 6],
    [2, 3, 6, 7], [2, 6, 7, 8], [3, 4, 5, 6], [3, 4, 5, 8], [3, 4, 6, 7], [4, 5, 6, 8], [4, 6,
    7, 8]]

/-- A collapse of the complex to nothing. -/
def ballC : List (LFace × ℕ) := [([1, 5, 6], 8), ([0, 3, 5], 8), ([1, 2, 7], 8), ([1, 7, 8], 5),
    ([0, 5, 8], 7), ([3, 4, 8], 5), ([0, 4, 7], 8), ([2, 3, 5], 6), ([3, 4, 5], 6), ([4, 7, 8],
    6), ([0, 1, 7], 5), ([5, 6, 8], 4), ([2, 3, 6], 7), ([1, 2, 8], 6), ([2, 3, 4], 7), ([4, 6,
    7], 3), ([2, 6, 8], 7), ([0, 4], 8), ([1, 2], 6), ([1, 7], 5), ([2, 3], 7), ([2, 4], 7),
    ([2, 8], 7), ([1, 6], 8), ([0, 3], 8), ([0, 1], 5), ([0, 5], 7), ([2, 5], 6), ([5, 7], 8),
    ([2, 7], 6), ([4, 7], 3), ([0, 7], 8), ([3, 4], 6), ([3, 8], 5), ([3, 7], 6), ([3, 5], 6),
    ([7, 8], 6), ([1, 5], 8), ([5, 6], 4), ([6, 8], 4), ([5, 8], 4), ([3], 6), ([0], 8), ([7],
    6), ([1], 8), ([5], 4), ([8], 4), ([2], 6), ([4], 6), ([], 6)]

def ballLink0 : List LFace := [[], [1], [3], [4], [5], [7], [8], [1, 5], [1, 7], [3, 5], [3, 8],
    [4, 7], [4, 8], [5, 7], [5, 8], [7, 8], [1, 5, 7], [3, 5, 8], [4, 7, 8], [5, 7, 8]]

def ballLinkC0 : List (LFace × ℕ) := [([1, 7], 5), ([4, 7], 8), ([7, 8], 5), ([5, 8], 3), ([7],
    5), ([4], 8), ([1], 5), ([8], 3), ([3], 5), ([], 5)]

def ballLink1 : List LFace := [[], [0], [2], [5], [6], [7], [8], [0, 5], [0, 7], [2, 6], [2, 7],
    [2, 8], [5, 6], [5, 7], [5, 8], [6, 8], [7, 8], [0, 5, 7], [2, 6, 8], [2, 7, 8], [5, 6, 8],
    [5, 7, 8]]

def ballLinkC1 : List (LFace × ℕ) := [([2, 6], 8), ([0, 5], 7), ([5, 6], 8), ([2, 8], 7), ([7,
    8], 5), ([0], 7), ([6], 8), ([2], 7), ([7], 5), ([8], 5), ([], 5)]

def ballLink2 : List LFace := [[], [1], [3], [4], [5], [6], [7], [8], [1, 6], [1, 7], [1, 8],
    [3, 4], [3, 5], [3, 6], [3, 7], [4, 7], [5, 6], [6, 7], [6, 8], [7, 8], [1, 6, 8], [1, 7,
    8], [3, 4, 7], [3, 5, 6], [3, 6, 7], [6, 7, 8]]

def ballLinkC2 : List (LFace × ℕ) := [([4, 7], 3), ([1, 7], 8), ([3, 7], 6), ([7, 8], 6), ([6,
    8], 1), ([3, 5], 6), ([7], 6), ([8], 1), ([4], 3), ([3], 6), ([5], 6), ([6], 1), ([], 1)]

def ballLink3 : List LFace := [[], [0], [2], [4], [5], [6], [7], [8], [0, 5], [0, 8], [2, 4],
    [2, 5], [2, 6], [2, 7], [4, 5], [4, 6], [4, 7], [4, 8], [5, 6], [5, 8], [6, 7], [0, 5, 8],
    [2, 4, 7], [2, 5, 6], [2, 6, 7], [4, 5, 6], [4, 5, 8], [4, 6, 7]]

def ballLinkC3 : List (LFace × ℕ) := [([2, 5], 6), ([2, 6], 7), ([6, 7], 4), ([2, 7], 4), ([0,
    5], 8), ([5, 6], 4), ([5, 8], 4), ([5], 4), ([2], 4), ([7], 4), ([0], 8), ([6], 4), ([4],
    8), ([], 8)]

def ballLink4 : List LFace := [[], [0], [2], [3], [5], [6], [7], [8], [0, 7], [0, 8], [2, 3],
    [2, 7], [3, 5], [3, 6], [3, 7], [3, 8], [5, 6], [5, 8], [6, 7], [6, 8], [7, 8], [0, 7, 8],
    [2, 3, 7], [3, 5, 6], [3, 5, 8], [3, 6, 7], [5, 6, 8], [6, 7, 8]]

def ballLinkC4 : List (LFace × ℕ) := [([3, 8], 5), ([2, 7], 3), ([5, 8], 6), ([0, 7], 8), ([3,
    7], 6), ([6, 7], 8), ([3, 5], 6), ([5], 6), ([0], 8), ([2], 3), ([3], 6), ([7], 8), ([6],
    8), ([], 8)]

def ballLink5 : List LFace := [[], [0], [1], [2], [3], [4], [6], [7], [8], [0, 1], [0, 3], [0,
    7], [0, 8], [1, 6], [1, 7], [1, 8], [2, 3], [2, 6], [3, 4], [3, 6], [3, 8], [4, 6], [4, 8],
    [6, 8], [7, 8], [0, 1, 7], [0, 3, 8], [0, 7, 8], [1, 6, 8], [1, 7, 8], [2, 3, 6], [3, 4, 6],
    [3, 4, 8], [4, 6, 8]]

def ballLinkC5 : List (LFace × ℕ) := [([2, 6], 3), ([3, 6], 4), ([0, 3], 8), ([0, 8], 7), ([0,
    1], 7), ([1, 6], 8), ([1, 8], 7), ([6, 8], 4), ([3, 4], 8), ([0], 7), ([1], 7), ([6], 4),
    ([2], 3), ([4], 8), ([7], 8), ([8], 3), ([], 3)]

def ballLink6 : List LFace := [[], [1], [2], [3], [4], [5], [7], [8], [1, 2], [1, 5], [1, 8],
    [2, 3], [2, 5], [2, 7], [2, 8], [3, 4], [3, 5], [3, 7], [4, 5], [4, 7], [4, 8], [5, 8], [7,
    8], [1, 2, 8], [1, 5, 8], [2, 3, 5], [2, 3, 7], [2, 7, 8], [3, 4, 5], [3, 4, 7], [4, 5, 8],
    [4, 7, 8]]

def ballLinkC6 : List (LFace × ℕ) := [([1, 5], 8), ([1, 8], 2), ([2, 5], 3), ([2, 8], 7), ([2,
    7], 3), ([3, 7], 4), ([5, 8], 4), ([3, 4], 5), ([4, 7], 8), ([1], 2), ([7], 8), ([2], 3),
    ([8], 4), ([3], 5), ([4], 5), ([], 5)]

def ballLink7 : List LFace := [[], [0], [1], [2], [3], [4], [5], [6], [8], [0, 1], [0, 4], [0,
    5], [0, 8], [1, 2], [1, 5], [1, 8], [2, 3], [2, 4], [2, 6], [2, 8], [3, 4], [3, 6], [4, 6],
    [4, 8], [5, 8], [6, 8], [0, 1, 5], [0, 4, 8], [0, 5, 8], [1, 2, 8], [1, 5, 8], [2, 3, 4],
    [2, 3, 6], [2, 6, 8], [3, 4, 6], [4, 6, 8]]

def ballLinkC7 : List (LFace × ℕ) := [([2, 4], 3), ([0, 1], 5), ([1, 2], 8), ([1, 5], 8), ([0,
    5], 8), ([2, 8], 6), ([2, 6], 3), ([6, 8], 4), ([4, 8], 0), ([3, 6], 4), ([1], 8), ([5], 8),
    ([8], 0), ([2], 3), ([0], 4), ([6], 4), ([3], 4), ([], 4)]

def ballLink8 : List LFace := [[], [0], [1], [2], [3], [4], [5], [6], [7], [0, 3], [0, 4], [0,
    5], [0, 7], [1, 2], [1, 5], [1, 6], [1, 7], [2, 6], [2, 7], [3, 4], [3, 5], [4, 5], [4, 6],
    [4, 7], [5, 6], [5, 7], [6, 7], [0, 3, 5], [0, 4, 7], [0, 5, 7], [1, 2, 6], [1, 2, 7], [1,
    5, 6], [1, 5, 7], [2, 6, 7], [3, 4, 5], [4, 5, 6], [4, 6, 7]]

def ballLinkC8 : List (LFace × ℕ) := [([0, 4], 7), ([0, 7], 5), ([0, 5], 3), ([3, 4], 5), ([4,
    5], 6), ([5, 7], 1), ([1, 7], 2), ([2, 7], 6), ([2, 6], 1), ([4, 6], 7), ([1, 6], 5), ([2],
    1), ([1], 5), ([4], 7), ([7], 6), ([0], 3), ([3], 5), ([5], 6), ([], 6)]

/-- The complex with 17 tetrahedra on 9 vertices. -/
def ball : List Face := ballL.map List.toFinset

theorem ball_range : ∀ G ∈ ball, G ⊆ Finset.range 9 := by
  have h : ballL.all (fun g => g.all (fun x => decide (x < 9))) = true := by decide +kernel
  intro G hG
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hG
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  intro x hx
  simpa using h g hg x (List.mem_toFinset.mp hx)

theorem ball_faces : facesCheck ballL ballF = true := by decide +kernel

theorem ball_acyclic (K : Type*) [CommRing K] : Acyclic K 9 (IsFace ball) :=
  acyclic_congr (facesCheck_sound ball_faces)
    (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballC _ (by decide +kernel) (by decide +kernel))

theorem ball_link_acyclic (K : Type*) [CommRing K] (v : ℕ) (hv : v < 9) :
    Acyclic K 9 (IsFace (link ball v)) := by
  rw [ball, link_map]
  interval_cases v
  · exact acyclic_congr (facesCheck_sound (fs := ballLink0) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC0 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := ballLink1) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC1 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := ballLink2) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC2 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := ballLink3) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC3 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := ballLink4) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC4 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := ballLink5) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC5 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := ballLink6) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC6 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := ballLink7) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC7 _ (by decide +kernel) (by decide +kernel))
  · exact acyclic_congr (facesCheck_sound (fs := ballLink8) (by decide +kernel))
      (acyclic_of_validTo K 9 _ (acyclic_nil K 9) ballLinkC8 _ (by decide +kernel) (by decide +kernel))

/-- The complex is 2-fold acyclic over every commutative ring. -/
theorem ball_two_fold (K : Type*) [CommRing K] : TwoFoldAcyclic K 9 ball := by
  refine ⟨ball_acyclic K, fun v hv => ball_link_acyclic K v ?_⟩
  obtain ⟨G, hG, hvG⟩ := hv
  simpa using ball_range G hG (hvG (Finset.mem_singleton_self v))

/-- No partition into rank-two intervals has lower ends forming a subcomplex. -/
theorem ball_no_closed_partition : ∀ P, RankTwoPartition ball P → ¬ ClosedBottoms P :=
  no_closed_partition _ ((isFace_iff ballL []).mpr (by decide +kernel))
    (emptyCheck_sound (N := 9) ball_range (by decide +kernel))

/-- There are exactly 100 faces. -/
theorem ball_face_count : ballF.length = 100 ∧ ballF.Nodup ∧
    ∀ F, (∃ l ∈ ballF, l.toFinset = F) ↔ IsFace ball F :=
  ⟨by decide +kernel, by decide +kernel, facesCheck_sound ball_faces⟩

end Stanley05
