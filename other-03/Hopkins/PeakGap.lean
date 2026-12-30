import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Stability of a strict pair of maxima

The perturbed curves are parametrised so that one critical point is
always at the same parameter. Strict concavity gives one common local
maximum neighborhood. Reflection handles the second point. Compactness
then upgrades the pointwise neighborhoods to a single cutoff in degree.
-/
namespace Hopkins
open Filter Set Topology

theorem strict_peak_of_negative_second {G : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Ioo a b) (hstat : deriv G t = 0)
    (hneg : ∀ x ∈ Ioo a b, DifferentiableAt ℝ G x ∧
      DifferentiableAt ℝ (deriv G) x ∧ deriv (deriv G) x < 0)
    {s : ℝ} (hs : s ∈ Ioo a b) (hne : s ≠ t) : G s < G t := by
  have hc : ContinuousOn G (Ioo a b) := fun x hx =>
    (hneg x hx).1.continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv G) (Ioo a b) := fun x hx =>
    (hneg x hx).2.1.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (deriv G) (Ioo a b) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) hd fun x hx =>
      (hneg x (interior_subset hx)).2.2
  rcases lt_or_gt_of_ne hne with h | h
  · have hsub : Icc s t ⊆ Ioo a b := Icc_subset_Ioo hs.1 ht.2
    have hmono : StrictMonoOn G (Icc s t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono hsub)
      rw [interior_Icc]
      intro x hx
      exact hstat ▸ hanti (hsub (Ioo_subset_Icc_self hx)) ht hx.2
    exact hmono (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  · have hsub : Icc t s ⊆ Ioo a b := Icc_subset_Ioo ht.1 hs.2
    have hmono : StrictAntiOn G (Icc t s) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono hsub)
      rw [interior_Icc]
      intro x hx
      exact hstat ▸ hanti ht (hsub (Ioo_subset_Icc_self hx)) hx.1
    exact hmono (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem eventual_strict_peak {G : ℕ → ℝ → ℝ} {t : ℝ}
    (hstat : ∀ᶠ i in atTop, deriv (G i) t = 0)
    (hneg : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (G p.1) p.2 ∧ DifferentiableAt ℝ (deriv (G p.1)) p.2 ∧
      deriv (deriv (G p.1)) p.2 < 0) :
    ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t, p.2 ≠ t → G p.1 p.2 < G p.1 t := by
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hneg
  obtain ⟨a,b,ht,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_iff.mp hQ)
  have hI : ∀ᶠ x in 𝓝 t, x ∈ Ioo a b := Ioo_mem_nhds ht.1 ht.2
  filter_upwards [((hP.and hstat).prod_mk hI)] with p hp hne
  exact strict_peak_of_negative_second ht hp.1.2
    (fun _ hx => hPQ hp.1.1 (hab hx)) hp.2 hne

/-- Compactness for joint filter estimates with an arbitrary index filter. -/
theorem eventually_forall_compact {X Y : Type*} [TopologicalSpace Y] {l : Filter X}
    {K : Set Y} (hK : IsCompact K) {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ p : X × Y in l ×ˢ 𝓝 y, P p.1 p.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  have h' : {p : X × Y | P p.1 p.2} ∈ l ×ˢ 𝓝ˢ K :=
    hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp h'
  filter_upwards [hU] with x hx y hy
  exact hUV (show (x,y) ∈ U ×ˢ V from ⟨hx,subset_of_mem_nhdsSet hV hy⟩)

/-- Persistence of strict domination everywhere except at the two
symmetric critical parameters. Joint convergence at each point suffices. -/
theorem peak_gap_within {F : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ s ∈ Icc (0:ℝ) 1, s ≠ t → s ≠ 1-t → F s < F t)
    (hlim : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun p : ℕ × ℝ => G p.1 p.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s) (𝓝 (F s)))
    (hsym : ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1, G i (1-s) = G i s)
    (hstat : ∀ᶠ i in atTop, deriv (G i) t = 0)
    (hneg : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (G p.1) p.2 ∧ DifferentiableAt ℝ (deriv (G p.1)) p.2 ∧
      deriv (deriv (G p.1)) p.2 < 0) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1, s ≠ t → s ≠ 1-t → G i s < G i t := by
  have hl : Tendsto (fun n => G n t) atTop (𝓝 (F t)) :=
    (hlim t (Ioo_subset_Icc_self ht)).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin (Ioo_subset_Icc_self ht)))
  have hnear := eventual_strict_peak hstat hneg
  suffices hu : ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1, s ∈ Icc (0:ℝ) 1 →
      s ≠ t → s ≠ 1-t → G i s < G i t from hu.mono (fun _ hi s hs => hi s hs hs)
  apply eventually_forall_compact isCompact_Icc
  intro s hs
  by_cases he : s = t
  · subst s
    exact hnear.mono fun _ h _ hn _ => h hn
  by_cases he' : s = 1-t
  · subst s
    have hmirror : Tendsto (fun p : ℕ × ℝ => (p.1, 1 - p.2))
        (atTop ×ˢ 𝓝 (1-t)) (atTop ×ˢ 𝓝 t) := by
      apply tendsto_fst.prodMk
      simpa only [sub_sub_cancel] using
        (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 (1-t))).const_sub 1
    have hI : ∀ᶠ y in 𝓝 (1-t), y ∈ Icc (0:ℝ) 1 :=
      Icc_mem_nhds (sub_pos.mpr ht.2) (sub_lt_self _ ht.1)
    filter_upwards [hmirror.eventually hnear, hsym.prod_mk hI] with p hp hsym' _ _ hn
    rw [← hsym'.1 p.2 hsym'.2]
    exact hp (fun h => hn (by change 1 - p.2 = t at h; linarith))
  · have hgap := (hlim s hs).eventually_lt (hl.comp tendsto_fst) (hmax s hs he he')
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hgap
    filter_upwards [hP.prod_mk (eventually_nhdsWithin_iff.mp hQ)] with p hp hmem _ _
    exact hPQ hp.1 (hp.2 hmem)

/-- Persistence of strict domination everywhere except at the two
symmetric critical parameters. Joint convergence at each point suffices. -/
theorem peak_gap {F : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ s ∈ Icc (0:ℝ) 1, s ≠ t → s ≠ 1-t → F s < F t)
    (hlim : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun p : ℕ × ℝ => G p.1 p.2)
      (atTop ×ˢ 𝓝 s) (𝓝 (F s)))
    (hsym : ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1, G i (1-s) = G i s)
    (hstat : ∀ᶠ i in atTop, deriv (G i) t = 0)
    (hneg : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (G p.1) p.2 ∧ DifferentiableAt ℝ (deriv (G p.1)) p.2 ∧
      deriv (deriv (G p.1)) p.2 < 0) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1, s ≠ t → s ≠ 1-t → G i s < G i t := by
  apply peak_gap_within ht hmax _ hsym hstat hneg
  exact fun s hs => (hlim s hs).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)

end Hopkins
