import Stanley05.Ball
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The ball sits in ℝ³ with straight tetrahedra

Nine integer points are given. Integer planes show that the four vertices of each
tetrahedron are affinely independent, and that any two faces meet exactly in the
convex hull of their common vertices. So the complex of `Ball.lean` is a geometric
simplicial complex in ℝ³.
-/

namespace Stanley05
open Finset

/-- Integer coordinates of the vertices 0,…,8. -/
def ballPts : List (ℤ × ℤ × ℤ) := [(2, -1, 2), (0, 2, -1), (0, 2, -2), (-2, -1, -1), (1, -2,
    -2), (-1, 1, 2), (0, 0, -1), (2, 0, -2), (1, -1, 0)]

/-- The vertex `v` as a point of ℝ³. -/
noncomputable def pt (v : ℕ) : Fin 3 → ℝ :=
  ![((ballPts.getD v (0, 0, 0)).1 : ℝ), ((ballPts.getD v (0, 0, 0)).2.1 : ℝ),
    ((ballPts.getD v (0, 0, 0)).2.2 : ℝ)]

/-- The plane `(a, b, c, d)` read at the vertex `v`: `a x + b y + c z - d`. -/
def evI (q : ℤ × ℤ × ℤ × ℤ) (v : ℕ) : ℤ :=
  let p := ballPts.getD v (0, 0, 0)
  q.1 * p.1 + q.2.1 * p.2.1 + q.2.2.1 * p.2.2 - q.2.2.2

/-- The same function on ℝ³. -/
def evR (q : ℤ × ℤ × ℤ × ℤ) (x : Fin 3 → ℝ) : ℝ := q.1 * x 0 + q.2.1 * x 1 + q.2.2.1 * x 2 - q.2.2.2

theorem evR_pt (q : ℤ × ℤ × ℤ × ℤ) (v : ℕ) : evR q (pt v) = (evI q v : ℝ) := by
  simp only [evR, pt, evI, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val]
  push_cast; ring

theorem evR_sum {ι : Type*} (q : ℤ × ℤ × ℤ × ℤ) (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 3 → ℝ) :
    evR q (∑ i ∈ s, w i • z i) = ∑ i ∈ s, w i * evR q (z i) + (∑ i ∈ s, w i - 1) * q.2.2.2 := by
  simp only [evR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, sub_mul,
    Finset.sum_mul, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e : ∀ (a : ℝ) (k : Fin 3), ∑ i ∈ s, w i * (a * z i k) = ∑ i ∈ s, a * (w i * z i k) :=
    fun a k => Finset.sum_congr rfl fun i _ => by ring
  rw [e, e, e]; ring

/-- Planes separating two tetrahedra along their common face. -/
def sepPlanes : List (ℤ × ℤ × ℤ × ℤ) := [(1, 1, 2, -2), (-5, -3, -4, -2), (1, 4, -3, -3), (-4,
    2, -1, -6), (1, 1, 0, 0), (-2, -1, -1, -1), (7, 1, 2, -2), (5, 2, 1, -1), (2, -1, 7, -10),
    (-7, -5, -4, -6), (1, 1, 1, 0), (1, -2, 2, -2), (-4, -3, 1, -1), (-1, 1, 2, -2), (-1, -1,
    -1, 0), (1, 2, -1, -1), (-3, -1, 0, -2), (1, 10, -7, -5), (1, 0, -1, 1), (1, -2, 1, -1), (0,
    -1, -2, 2), (-1, -2, 1, 1), (-3, -1, -2, -2), (1, -2, 5, -5), (1, 1, 5, -8), (-1, -1, 0, 0),
    (-1, 0, 1, -1), (1, -1, 0, 2), (2, 1, 1, 1), (-1, -1, -2, 2), (1, 2, 2, -2), (3, 2, -1, 1),
    (-3, -2, 1, -1), (1, 3, 2, -2), (-1, 1, -3, 3), (-2, 1, -4, 4), (-1, 2, -5, 5), (-2, 4, 1,
    -6), (5, 3, 4, 2), (7, 4, 5, 3), (-8, -12, -3, -10), (-3, 0, -1, 1), (2, -1, 0, 3), (1, -1,
    -2, 2), (2, 3, -1, -1), (0, -1, -3, 3), (2, -1, 4, -4), (1, -2, -4, 4), (-1, -10, 7, 5),
    (-1, 0, 0, 0), (-1, 1, 0, 0), (-1, 2, -1, 1), (-1, 2, 1, -1), (3, 1, 0, 2), (2, -1, -1, 3),
    (-1, 2, -2, 2), (-2, -3, 1, 1), (3, 1, 2, 2), (-1, -3, -2, 2), (-5, -2, -1, 1), (-1, -4, 3,
    3), (-1, 2, 4, -4), (2, -4, -1, 6), (4, -2, 1, 6), (-1, -1, -5, 8), (-2, 1, -7, 10), (7, 5,
    4, 6), (8, 12, 3, 10)]

/-- Planes through three vertices of a tetrahedron, positive at the fourth. -/
def cornerPlanes : List (ℤ × ℤ × ℤ × ℤ) := [(-9, -8, -2, -14), (-8, -12, -3, -10), (-8, 4, 1,
    -18), (-7, -5, -4, -6), (-7, -1, -2, 2), (-6, -9, -5, -13), (-5, -3, -4, -2), (-5, -2, -1,
    1), (-4, 2, -1, -6), (-3, -2, 1, -1), (-3, -1, -2, -2), (-3, -1, 0, -2), (-2, -3, 1, 1),
    (-2, -1, -1, -1), (-2, 1, -7, 10), (-2, 1, -4, 4), (-2, 4, 1, -6), (-1, -10, 7, 5), (-1, -4,
    3, 3), (-1, -3, -2, 2), (-1, -2, 1, 1), (-1, -1, -5, 8), (-1, -1, -2, 2), (-1, -1, -1, 0),
    (-1, -1, 0, -2), (-1, -1, 0, 0), (-1, 0, 1, -1), (-1, 1, 2, -2), (-1, 2, -5, 5), (-1, 2, -2,
    2), (-1, 2, -1, 1), (-1, 2, 4, -4), (0, 0, 1, -2), (0, 1, 0, -1), (1, -2, -4, 4), (1, -2, 1,
    -1), (1, -2, 2, -2), (1, -2, 5, -5), (1, -1, -2, 2), (1, 0, -1, 1), (1, 0, 0, 0), (1, 1, 0,
    0), (1, 1, 1, 0), (1, 1, 2, -2), (1, 1, 5, -8), (1, 2, -1, -1), (1, 3, 2, -2), (1, 4, -3,
    -3), (1, 6, -3, -5), (1, 10, -7, -5), (2, -4, -1, 6), (2, -1, 4, -4), (2, -1, 7, -10), (2,
    1, 1, 1), (2, 2, -1, 0), (2, 3, -1, -1), (3, 0, 1, -1), (3, 1, 0, 2), (3, 1, 2, 2), (3, 2,
    -1, 1), (4, -2, 1, 6), (4, 1, 11, -20), (5, 2, 1, -1), (5, 3, 4, 2), (6, 9, -8, -13), (7, 5,
    4, 6), (8, 12, 3, 10), (11, -7, 1, -16)]

theorem sep_check : ballL.all (fun G => ballL.all fun H => G == H || sepPlanes.any fun q =>
    G.all (fun v => decide (0 ≤ evI q v)) && H.all (fun v => decide (evI q v ≤ 0)) &&
    G.all (fun v => H.contains v || decide (0 < evI q v))) = true := by decide +kernel

theorem corner_check : ballL.all (fun G => G.all fun v => cornerPlanes.any fun q =>
    decide (0 < evI q v) && G.all (fun u => u == v || decide (evI q u = 0))) = true := by
  decide +kernel

/-- If every vertex of `A` outside `S` is strictly on one side of a plane that
separates `A` from `B`, then the hulls of `A` and `B` meet inside that of `A ∩ S`. -/
theorem hull_reduce (A B S : Finset ℕ)
    (h : ∀ v ∈ A, v ∉ S → ∃ q, (∀ u ∈ A, 0 ≤ evI q u) ∧ 0 < evI q v ∧ ∀ u ∈ B, evI q u ≤ 0)
    {x : Fin 3 → ℝ} (hA : x ∈ convexHull ℝ (pt '' (A : Set ℕ)))
    (hB : x ∈ convexHull ℝ (pt '' (B : Set ℕ))) :
    x ∈ convexHull ℝ (pt '' ((A ∩ S : Finset ℕ) : Set ℕ)) := by
  classical
  obtain ⟨ι, _, w, z, w0, w1, hz, hx⟩ := mem_convexHull_iff_exists_fintype.mp hA
  obtain ⟨κ, _, w', z', w0', w1', hz', hx'⟩ := mem_convexHull_iff_exists_fintype.mp hB
  choose v hv hvz using hz
  choose v' hv' hvz' using hz'
  have key : ∀ i, w i ≠ 0 → v i ∈ S := by
    intro i hi
    by_contra hS
    obtain ⟨q, q1, q2, q3⟩ := h (v i) (Finset.mem_coe.mp (hv i)) hS
    have e1 : evR q x = ∑ j, w j * evI q (v j) := by
      rw [← hx, evR_sum, w1, sub_self, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [← hvz j, evR_pt]
    have e2 : evR q x ≤ 0 := by
      rw [← hx', evR_sum, w1', sub_self, zero_mul, add_zero]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [← hvz' j, evR_pt]
      exact mul_nonpos_of_nonneg_of_nonpos (w0' j)
        (by exact_mod_cast q3 _ (Finset.mem_coe.mp (hv' j)))
    have pos : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ w j * (evI q (v j) : ℝ) := fun j _ =>
      mul_nonneg (w0 j) (by exact_mod_cast q1 _ (Finset.mem_coe.mp (hv j)))
    have z1 := (Finset.sum_eq_zero_iff_of_nonneg pos).mp
      (le_antisymm (e1 ▸ e2) (Finset.sum_nonneg pos)) i (Finset.mem_univ i)
    rcases mul_eq_zero.mp z1 with h1 | h1
    · exact hi h1
    · have : evI q (v i) = 0 := by exact_mod_cast h1
      omega
  have c1 : Finset.univ.centerMass w z = x := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ w1, hx]
  rw [← c1, ← Finset.centerMass_filter_ne_zero]
  refine Finset.centerMass_mem_convexHull _ (fun i _ => w0 i) ?_ fun i hi => ?_
  · rw [Finset.sum_filter_ne_zero, w1]; exact one_pos
  · have hi' := (Finset.mem_filter.mp hi).2
    exact ⟨v i, Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp (hv i), key i hi'⟩), hvz i⟩

theorem ball_sep {G H : LFace} (hG : G ∈ ballL) (hH : H ∈ ballL) (hne : G ≠ H) :
    ∃ q, (∀ v ∈ G, 0 ≤ evI q v) ∧ (∀ v ∈ H, evI q v ≤ 0) ∧ ∀ v ∈ G, v ∉ H → 0 < evI q v := by
  have h := sep_check
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h
  rcases h G hG H hH with h | ⟨q, _, ⟨h1, h2⟩, h3⟩
  · exact absurd h hne
  · exact ⟨q, h1, h2, fun v hv hn => (h3 v hv).resolve_left hn⟩

theorem ball_corner {G : LFace} (hG : G ∈ ballL) {v : ℕ} (hv : v ∈ G) :
    ∃ q, 0 < evI q v ∧ ∀ u ∈ G, u ≠ v → evI q u = 0 := by
  have h := corner_check
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨q, _, h1, h2⟩ := h G hG v hv
  exact ⟨q, h1, fun u hu hn => (h2 u hu).resolve_left hn⟩

/-- The vertices of every face are affinely independent points. -/
theorem ball_indep {A : Face} (hA : IsFace ball A) :
    AffineIndependent ℝ (fun v : {v // v ∈ A} => pt v) := by
  obtain ⟨G', hG', hAG⟩ := hA
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hG'
  rw [affineIndependent_iff]
  intro s w h0 h1 e he
  obtain ⟨q, q1, q2⟩ := ball_corner hG (List.mem_toFinset.mp (hAG e.2))
  have h2 := evR_sum q s w (fun v => pt v)
  rw [h1, h0] at h2
  have h3 : ∑ i ∈ s, w i * evR q (pt i) = w e * evI q e := by
    rw [Finset.sum_eq_single_of_mem e he, evR_pt]
    intro u _ hu
    rw [evR_pt, q2 u (List.mem_toFinset.mp (hAG u.2)) (fun h => hu (Subtype.ext h))]; simp
  rw [h3] at h2
  have h4 : w e * (evI q e : ℝ) = 0 := by
    simp only [evR, Pi.zero_apply, mul_zero] at h2; linarith
  rcases mul_eq_zero.mp h4 with h | h
  · exact h
  · have : evI q e = 0 := by exact_mod_cast h
    omega

/-- Two faces meet exactly in the convex hull of their common vertices. -/
theorem ball_inter {A B : Face} (hA : IsFace ball A) (hB : IsFace ball B) :
    convexHull ℝ (pt '' (A : Set ℕ)) ∩ convexHull ℝ (pt '' (B : Set ℕ)) =
      convexHull ℝ (pt '' ((A ∩ B : Finset ℕ) : Set ℕ)) := by
  classical
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono (Set.image_subset _ (by exact_mod_cast Finset.inter_subset_left)))
    (convexHull_mono (Set.image_subset _ (by exact_mod_cast Finset.inter_subset_right))))
  rintro x ⟨xA, xB⟩
  obtain ⟨G', hG', hAG⟩ := hA
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hG'
  obtain ⟨H', hH', hBH⟩ := hB
  obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hH'
  have mG : ∀ {v}, v ∈ A → v ∈ G := fun h => List.mem_toFinset.mp (hAG h)
  have mH : ∀ {v}, v ∈ B → v ∈ H := fun h => List.mem_toFinset.mp (hBH h)
  have s1 : x ∈ convexHull ℝ (pt '' ((A ∩ H.toFinset : Finset ℕ) : Set ℕ)) := by
    refine hull_reduce A B _ (fun v hv hn => ?_) xA xB
    have hvH : v ∉ H := fun h => hn (List.mem_toFinset.mpr h)
    obtain ⟨q, q1, q2, q3⟩ := ball_sep hG hH (fun e => hvH (e ▸ mG hv))
    exact ⟨q, fun u hu => q1 u (mG hu), q3 v (mG hv) hvH, fun u hu => q2 u (mH hu)⟩
  have s2 := hull_reduce (A ∩ H.toFinset) B B (fun v hv hn => ?_) s1 xB
  · refine convexHull_mono (Set.image_subset _ ?_) s2
    intro v hv
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at hv ⊢
    exact ⟨hv.1.1, hv.2⟩
  · obtain ⟨_, hvH⟩ := Finset.mem_inter.mp hv
    obtain ⟨q, q1, q2⟩ := ball_corner hH (List.mem_toFinset.mp hvH)
    refine ⟨q, fun u hu => ?_, q1, fun u hu => ?_⟩
    · by_cases e : u = v
      · rw [e]; exact q1.le
      · exact (q2 u (List.mem_toFinset.mp (Finset.mem_inter.mp hu).2) e).ge
    · exact (q2 u (mH hu) fun e => hn (e ▸ hu)).le

/-- The nine points are different. -/
theorem pt_injOn : Set.InjOn pt (Finset.range 9 : Set ℕ) := by
  have h : (List.range 9).all (fun a => (List.range 9).all fun b => a == b ||
      !(ballPts.getD a (0, 0, 0) == ballPts.getD b (0, 0, 0))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
  intro a ha b hb e
  refine (h a (by simpa using ha) b (by simpa using hb)).resolve_right fun hn => hn ?_
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val, Int.cast_inj] at e0 e1 e2
  exact Prod.ext e0 (Prod.ext e1 e2)

theorem ball_face_range {A : Face} (hA : IsFace ball A) : A ⊆ Finset.range 9 := by
  obtain ⟨G, hG, h⟩ := hA; exact h.trans (ball_range G hG)

/-- The ball as a geometric simplicial complex in ℝ³, in the sense of Mathlib. -/
noncomputable def ballComplex : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) := by
  classical
  exact
  { faces := {s | ∃ A, A.Nonempty ∧ IsFace ball A ∧ s = A.image pt}
    not_empty_mem := by
      rintro ⟨A, hA, _, h⟩
      exact (hA.image pt).ne_empty h.symm
    indep := by
      rintro s ⟨A, _, hA, rfl⟩
      have h := (ball_indep hA).range
      have e : Set.range (fun v : {v // v ∈ A} => pt v) = ((A.image pt : Finset _) : Set _) := by
        ext x; simp
      rw [e] at h; exact h
    down_closed := by
      rintro s t ⟨A, _, hA, rfl⟩ hts ht
      refine ⟨A.filter (fun v => pt v ∈ t), ?_, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr ht
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx)
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hx⟩⟩
      · obtain ⟨G, hG, h⟩ := hA; exact ⟨G, hG, (Finset.filter_subset _ _).trans h⟩
      · ext x; simp only [Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx)
          exact ⟨v, ⟨hv, hx⟩, rfl⟩
        · rintro ⟨v, ⟨_, h⟩, rfl⟩; exact h
    inter_subset_convexHull := by
      rintro s t ⟨A, _, hA, rfl⟩ ⟨B, _, hB, rfl⟩
      simp only [Finset.coe_image]
      rw [ball_inter hA hB, Finset.coe_inter]
      exact convexHull_mono (Set.image_inter_subset _ _ _) }

end Stanley05
