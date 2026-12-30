import Hopkins.ArcData
import Hopkins.StepClock

/-!
# Joining smooth arcs with constant extensions

The translated summands are constant outside their own time intervals.
This makes the sum continuously differentiable at the joins. A peak
in the middle arc stays exactly at time one half.
-/
namespace Hopkins
open Filter Topology Set

theorem smooth_link (P : ℂ → Prop) (f : ℝ → ℂ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f t)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, P (f t)) : SmoothLink P (f 0) (f 1) := by
  obtain ⟨H,hH,hI,h0,h1,_⟩ := step_clock
  refine ⟨f ∘ H,contDiff_iff_contDiffAt.mpr (fun t =>
    (hf _ (hI t)).comp t hH.contDiffAt),?_,?_,fun t => hp _ (hI t)⟩
  · exact fun t ht => congrArg f (h0 t ht)
  · exact fun t ht => congrArg f (h1 t ht)

theorem SmoothLink.trans {P : ℂ → Prop} {a b c : ℂ}
    (h : SmoothLink P a b) (h' : SmoothLink P b c) : SmoothLink P a c := by
  obtain ⟨f,hf,f0,f1,hp⟩ := h
  obtain ⟨g,hg,g0,g1,hq⟩ := h'
  let u (t : ℝ) := f (2*t) + g (2*t-1) - b
  have ht : ContDiff ℝ 1 (fun t : ℝ => 2*t) := contDiff_const.mul contDiff_id
  have hu : ContDiff ℝ 1 u :=
    ((hf.comp ht).add (hg.comp (ht.sub contDiff_const))).sub contDiff_const
  have hl (t : ℝ) (h : 2*t ≤ 1) : u t = f (2*t) := by
    unfold u
    rw [g0 _ (by linarith),add_sub_cancel_right]
  have hr (t : ℝ) (h : 1 ≤ 2*t) : u t = g (2*t-1) := by
    unfold u
    rw [f1 _ h, add_sub_cancel_left]
  refine ⟨u,hu,?_,?_,?_⟩
  · intro t ht
    exact (hl t (by linarith)).trans (f0 _ (by linarith))
  · intro t ht
    exact (hr t (by linarith)).trans (g1 _ (by linarith))
  · intro t
    rcases le_total (2*t) 1 with ht|ht
    · rw [hl t ht]
      exact hp _
    · rw [hr t ht]
      exact hq _

theorem PeakLink.extend {P : ℂ → Prop} {U : ℂ → ℂ} {a b c d : ℂ}
    (h : PeakLink P b c U) (h₁ : SmoothLink P a b) (h₂ : SmoothLink P c d) :
    PeakLink P a d U := by
  obtain ⟨f,hf,f0,f1,hp⟩ := h₁
  obtain ⟨g,hg,g0,g1,hq,k,hk,hmid⟩ := h
  obtain ⟨r,hr,r0,r1,hs⟩ := h₂
  let u (t : ℝ) := f (3*t) + g (3*t-1) + r (3*t-2) - b - c
  have ht : ContDiff ℝ 1 (fun t : ℝ => 3*t) := contDiff_const.mul contDiff_id
  have hu : ContDiff ℝ 1 u :=
    ((((hf.comp ht).add (hg.comp (ht.sub contDiff_const))).add
      (hr.comp (ht.sub contDiff_const))).sub contDiff_const).sub contDiff_const
  have hl (t : ℝ) (h : 3*t ≤ 1) : u t = f (3*t) := by
    unfold u
    rw [g0 _ (by linarith),r0 _ (by linarith)]
    ring
  have hc (t : ℝ) (h : 1 ≤ 3*t) (h' : 3*t ≤ 2) : u t = g (3*t-1) := by
    unfold u
    rw [f1 _ h,r0 _ (by linarith)]
    ring
  have hh (t : ℝ) (h : 2 ≤ 3*t) : u t = r (3*t-2) := by
    unfold u
    rw [f1 _ (by linarith),g1 _ (by linarith)]
    ring
  refine ⟨u,hu,?_,?_,?_,3*k,mul_ne_zero (by norm_num) hk,?_⟩
  · intro t ht
    exact (hl t (by linarith)).trans (f0 _ (by linarith))
  · intro t ht
    exact (hh t (by linarith)).trans (r1 _ (by linarith))
  · intro t hne
    rcases le_total (3*t) 1 with ht|ht
    · rw [hl _ ht]
      exact hp _
    rcases le_total (3*t) 2 with ht'|ht'
    · rw [hc _ ht ht']
      exact hq _ (fun h => hne (by linarith))
    rw [hh _ ht']
    exact hs _
  · have ht' : Tendsto (fun t : ℝ => 3*t-1) (𝓝 (1/2:ℝ)) (𝓝 (1/2:ℝ)) := by
      simpa only [show (3:ℝ)*(1/2)-1 = 1/2 by norm_num] using (ht.sub (contDiff_const (c := (1:ℝ)))).continuous.tendsto (1/2:ℝ)
    filter_upwards [ht'.eventually hmid, lt_mem_nhds (by norm_num : (1:ℝ)/3 < 1/2),
      gt_mem_nhds (by norm_num : (1:ℝ)/2 < 2/3)] with t hs hl' hr'
    rw [hc t (by linarith) (by linarith),hs]
    congr 1
    ring

end Hopkins
