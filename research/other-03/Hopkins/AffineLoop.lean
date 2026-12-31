import Hopkins.MovePoint
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Stability of winding under real affine deformations

On the compact image of the loop, the ratio of the deformed point to
the original point is uniformly close to 1. Its principal argument is
continuous and vanishes at the two endpoints of the parametrisation.
Adding it to the original argument lift preserves the winding exactly.
-/
namespace Hopkins
open Filter Topology Set
open scoped ComplexConjugate

theorem movePoint_symm {c : ℝ → ℂ}
    (hc : ∀ t ∈ Icc (0:ℝ) 1, c (1-t) = conj (c t)) (z w : ℂ) :
    ∀ t ∈ Icc (0:ℝ) 1, (movePoint z w ∘ c) (1-t) = conj ((movePoint z w ∘ c) t) := by
  intro t ht
  rw [Function.comp_apply,Function.comp_apply,hc t ht,movePoint_conj]

private theorem movePoint_near {K : Set ℂ} (hc : IsCompact K)
    (hd : ∀ u ∈ K, ‖u‖ ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : 0 < z.im) :
    ∀ᶠ w in 𝓝 z, ∀ u ∈ K,
      ‖movePoint z w u‖ ∈ Ioo (0:ℝ) 1 ∧ 0 < (movePoint z w u / u).re := by
  apply hc.eventually_forall_of_forall_eventually
  intro u hu
  have hn : u ≠ 0 := norm_pos_iff.mp (hd u hu).1
  have hp : Tendsto (fun p : ℂ × ℂ => movePoint z p.1 p.2) (𝓝 (z,u)) (𝓝 u) :=
    tendsto_movePoint hz continuousAt_fst continuousAt_snd
  have hq : Tendsto (fun p : ℂ × ℂ => (movePoint z p.1 p.2 / p.2).re)
      (𝓝 (z,u)) (𝓝 (1:ℝ)) := by
    simpa only [Function.comp_def,Pi.div_apply,div_self hn,Complex.one_re] using
      Complex.continuous_re.continuousAt.tendsto.comp
        (hp.div (continuousAt_snd (p := (z,u))).tendsto hn)
  exact (hp.norm.eventually (isOpen_Ioo.mem_nhds (hd u hu))).and
    (hq.eventually_const_lt zero_lt_one)

private theorem direction_adjust (u v : ℂ) (θ : ℝ)
    (hu : u ≠ 0) (he : u = (‖u‖:ℂ) * direction θ) :
    v = (‖v‖:ℂ) * direction (θ + (v/u).arg) := by
  have hv : v = u * (v/u) := (mul_div_cancel₀ v hu).symm
  have hm : ‖v‖ = ‖u‖ * ‖v/u‖ := by rw [← norm_mul, ← hv]
  have hq : direction (θ + (v/u).arg) = direction θ * direction (v/u).arg := by
    rw [direction,direction,direction,Complex.ofReal_add,add_mul,Complex.exp_add]
  have hq' : (‖v/u‖:ℂ) * direction (v/u).arg = v/u :=
    Complex.norm_mul_exp_arg_mul_I (v/u)
  rw [hm,Complex.ofReal_mul,hq,mul_mul_mul_comm,← he,hq',← hv]

private theorem turn_of_ratio {c d : ℝ → ℂ} (hc : OneTurn c)
    (hl : d 1 = d 0) (hd : ContinuousOn d (Icc 0 1))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖d t‖ ∈ Ioo (0:ℝ) 1)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < (d t / c t).re)
    (hci : conj (d 0) = d 0) : OneTurn d := by
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : c t ≠ 0 :=
    norm_pos_iff.mp (hc.disk t ht).1
  obtain ⟨θ,hθ,h0,h1,he⟩ := hc.lift
  have hr : conj (c 0) = c 0 := by
    have h := he 0 (left_mem_Icc.mpr zero_le_one)
    simp only [h0,direction,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at h
    exact (congrArg (starRingEnd ℂ) h).trans ((Complex.conj_ofReal _).trans h.symm)
  have ha : ContinuousOn (fun t => (d t / c t).arg) (Icc 0 1) := by
    intro t ht
    exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hp t ht)))).comp_continuousWithinAt
      (f := fun u => d u / c u) ((hd.div hc.cont hn) t ht)
  have ha0 : (d 0 / c 0).arg = 0 := by
    refine Complex.arg_eq_zero_iff.mpr ⟨(hp _ (left_mem_Icc.mpr zero_le_one)).le,
      Complex.conj_eq_iff_im.mp ?_⟩
    rw [map_div₀,hci,hr]
  refine ⟨hl,hd,hb,fun t => θ t + (d t / c t).arg,hθ.add ha,?_,?_,?_⟩
  · simp only [h0,ha0,add_zero]
  · simp only [h1,hl,hc.loop,ha0,add_zero]
  · exact fun t ht => direction_adjust (c t) (d t) (θ t) (hn t ht) (he t ht)

theorem OneTurn.movePoint_eventually {c : ℝ → ℂ} (hc : OneTurn c)
    {z : ℂ} (hz : 0 < z.im) {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 z)) :
    ∀ᶠ i in atTop, OneTurn (movePoint z (w i) ∘ c) := by
  have hcompact := isCompact_Icc.image_of_continuousOn hc.cont
  have hK : ∀ u ∈ c '' Icc (0:ℝ) 1, ‖u‖ ∈ Ioo (0:ℝ) 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact hc.disk t ht
  obtain ⟨θ,_,h0,_,he⟩ := hc.lift
  have hr : conj (c 0) = c 0 := by
    have h := he 0 (left_mem_Icc.mpr zero_le_one)
    simp only [h0,direction,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at h
    exact (congrArg (starRingEnd ℂ) h).trans ((Complex.conj_ofReal _).trans h.symm)
  filter_upwards [hw.eventually (movePoint_near hcompact hK hz)] with i hi
  let d := movePoint z (w i) ∘ c
  have hd : ContinuousOn d (Icc 0 1) :=
    (continuousOn_const.mul hc.cont).add continuousOn_const
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < (d t / c t).re :=
    (hi _ (mem_image_of_mem c ht)).2
  have hl : d 1 = d 0 := by simp only [d,Function.comp_apply,hc.loop]
  have hdr : conj (d 0) = d 0 := by
    simp only [d, Function.comp_apply, ← movePoint_conj, hr]
  exact turn_of_ratio hc hl hd (fun t ht => (hi (c t) (mem_image_of_mem c ht)).1) hp hdr

end Hopkins
