import Mathlib.RepresentationTheory.Basic
import RootPolytopeProjections.ConvexAverage

/-!
# Finite-group orbit averages

This file packages the representation-theoretic part of the highest-root
argument: the normalized orbit sum lies in the orbit polytope and is fixed by
the acting group.
-/

namespace RootPolytopeProjections

open Set
open scoped BigOperators Pointwise

variable {G E : Type*}
  [Group G]
  [Fintype G]

open scoped InnerProductSpace

noncomputable def orbitAverage [AddCommGroup E] [Module ℝ E]
    (ρ : Representation ℝ G E) (x : E) : E :=
  ((Fintype.card G : ℝ)⁻¹) • ρ.norm x

theorem orbitAverage_mem_convexHull_range
    [AddCommGroup E] [Module ℝ E]
    [Nonempty G] (ρ : Representation ℝ G E) (x : E) :
    orbitAverage ρ x ∈ convexHull ℝ (Set.range fun g : G => ρ g x) := by
  simpa [orbitAverage, Representation.norm, Finset.smul_sum] using
    (finite_average_mem_convexHull_range fun g : G => ρ g x)

theorem orbitAverage_fixed
    [AddCommGroup E] [Module ℝ E]
    (ρ : Representation ℝ G E) (g : G) (x : E) :
    ρ g (orbitAverage ρ x) = orbitAverage ρ x := by
  simp [orbitAverage]

theorem gauge_orbitPolytope_le_inv_of_average_eq_smul
    [AddCommGroup E] [Module ℝ E]
    [Nonempty G]
    (ρ : Representation ℝ G E) (x : E) {c : ℝ} (hc : 0 < c) {ω : E}
    (haverage : orbitAverage ρ x = c • ω) :
    gauge (convexHull ℝ (Set.range fun g : G => ρ g x)) ω ≤ c⁻¹ :=
  gauge_le_inv_of_eq_smul_mem _ hc
    (orbitAverage_mem_convexHull_range ρ x) haverage

theorem orbitAverage_eq_inner_div_normSq_smul_of_fixed_line
    [Nonempty G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Representation ℝ G E) (x ω : E)
    (hω : ω ≠ 0)
    (hωfixed : ∀ g : G, ρ g ω = ω)
    (hisometry : ∀ (g : G) (u v : E),
      ⟪ρ g u, ρ g v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hfixedLine : ∀ y : E, (∀ g : G, ρ g y = y) →
      y ∈ Submodule.span ℝ {ω}) :
    orbitAverage ρ x = (⟪x, ω⟫_ℝ / ‖ω‖ ^ 2) • ω := by
  have hpair (g : G) : ⟪ρ g x, ω⟫_ℝ = ⟪x, ω⟫_ℝ := by
    calc
      ⟪ρ g x, ω⟫_ℝ = ⟪ρ g x, ρ g ω⟫_ℝ := by rw [hωfixed g]
      _ = ⟪x, ω⟫_ℝ := hisometry g x ω
  have haveragePair : ⟪orbitAverage ρ x, ω⟫_ℝ = ⟪x, ω⟫_ℝ := by
    simp only [orbitAverage, Representation.norm, LinearMap.sum_apply]
    rw [real_inner_smul_left, sum_inner]
    simp [hpair]
  have hspan : orbitAverage ρ x ∈ Submodule.span ℝ {ω} :=
    hfixedLine _ fun g => orbitAverage_fixed ρ g x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  have hcoeff : c = ⟪x, ω⟫_ℝ / ‖ω‖ ^ 2 := by
    have hmul : c * ‖ω‖ ^ 2 = ⟪x, ω⟫_ℝ := by
      rw [← haveragePair, ← hc, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hω))).2 hmul
  rw [← hc, hcoeff]

theorem gauge_le_normSq_div_of_orbit_average_data
    [Nonempty G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Set E) (hP : Convex ℝ P)
    (ρ : Representation ℝ G E) (x ω : E) (m d : ℝ)
    (hω : ω ≠ 0)
    (hm : 0 < m) (hd : 0 < d)
    (hωfixed : ∀ g : G, ρ g ω = ω)
    (hisometry : ∀ (g : G) (u v : E),
      ⟪ρ g u, ρ g v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hfixedLine : ∀ y : E, (∀ g : G, ρ g y = y) →
      y ∈ Submodule.span ℝ {ω})
    (horbit : ∀ g : G, ρ g x ∈ P)
    (hinner : ⟪x, ω⟫_ℝ = m * d) :
    gauge P ω ≤ ‖ω‖ ^ 2 / (m * d) := by
  have haverage : orbitAverage ρ x = (m * d / ‖ω‖ ^ 2) • ω := by
    rw [orbitAverage_eq_inner_div_normSq_smul_of_fixed_line
      ρ x ω hω hωfixed hisometry hfixedLine, hinner]
  have haverageMem : orbitAverage ρ x ∈ P := by
    apply (convexHull_min ?_ hP) (orbitAverage_mem_convexHull_range ρ x)
    rintro y ⟨g, rfl⟩
    exact horbit g
  have hc : 0 < m * d / ‖ω‖ ^ 2 := by
    exact div_pos (mul_pos hm hd) (sq_pos_of_pos (norm_pos_iff.mpr hω))
  calc
    gauge P ω ≤ (m * d / ‖ω‖ ^ 2)⁻¹ :=
      gauge_le_inv_of_eq_smul_mem P hc haverageMem haverage
    _ = ‖ω‖ ^ 2 / (m * d) := by
      field_simp

theorem mem_inv_smul_of_orbit_average_data
    [Nonempty G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Set E) (hP : Convex ℝ P)
    (ρ : Representation ℝ G E) (x ω : E) (m d : ℝ)
    (hω : ω ≠ 0)
    (hm : 0 < m) (hd : 0 < d)
    (hωfixed : ∀ g : G, ρ g ω = ω)
    (hisometry : ∀ (g : G) (u v : E),
      ⟪ρ g u, ρ g v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hfixedLine : ∀ y : E, (∀ g : G, ρ g y = y) →
      y ∈ Submodule.span ℝ {ω})
    (horbit : ∀ g : G, ρ g x ∈ P)
    (hinner : ⟪x, ω⟫_ℝ = m * d) :
    ω ∈ (m * d / ‖ω‖ ^ 2)⁻¹ • P := by
  have haverage : orbitAverage ρ x = (m * d / ‖ω‖ ^ 2) • ω := by
    rw [orbitAverage_eq_inner_div_normSq_smul_of_fixed_line
      ρ x ω hω hωfixed hisometry hfixedLine, hinner]
  have haverageMem : orbitAverage ρ x ∈ P := by
    apply (convexHull_min ?_ hP) (orbitAverage_mem_convexHull_range ρ x)
    rintro y ⟨g, rfl⟩
    exact horbit g
  have hc : 0 < m * d / ‖ω‖ ^ 2 :=
    div_pos (mul_pos hm hd) (sq_pos_of_pos (norm_pos_iff.mpr hω))
  refine ⟨orbitAverage ρ x, haverageMem, ?_⟩
  rw [haverage]
  exact inv_smul_smul₀ hc.ne' ω

end RootPolytopeProjections
