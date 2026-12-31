import Hopkins.PairPersistence
import Hopkins.TCPhaseGap

/-!
# A quadratic height loss on the entire moving contour

Strict curvature controls one saddle uniformly, and reflection controls the
other. Joint convergence and compactness give the same quadratic estimate
away from the two saddles, with a possibly smaller coefficient.
-/

noncomputable section
namespace Hopkins
open Filter Topology Set Metric
open scoped ComplexConjugate

def tcPeakSq (t s : ℝ) := min ((s-t)^2) ((s-(1-t))^2)

theorem tcPeakSq_nonneg (t s : ℝ) : 0 ≤ tcPeakSq t s :=
  le_min (sq_nonneg _) (sq_nonneg _)

theorem tcPeakSq_mirror (t s : ℝ) : tcPeakSq t (1-s) = tcPeakSq t s := by
  rw [tcPeakSq, tcPeakSq, min_comm]
  congr 1 <;> ring

private theorem tc_quadratic_deriv (c t s : ℝ) :
    HasDerivAt (fun x => c*(x-t)^2) (2*c*(s-t)) s := by
  apply ((((hasDerivAt_id' s).sub_const t).pow 2).const_mul c).congr_deriv
  norm_num
  ring

private theorem tc_quadratic_second {G : ℝ → ℝ} {c t s : ℝ}
    (hd : ∀ᶠ x in 𝓝 s, DifferentiableAt ℝ G x)
    (hd' : DifferentiableAt ℝ (deriv G) s) :
    HasDerivAt (deriv (fun x => G x + c*(x-t)^2)) (deriv (deriv G) s + 2*c) s := by
  have hp : HasDerivAt (fun x => 2*c*(x-t)) (2*c) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t).const_mul (2*c)
  apply (hd'.hasDerivAt.add hp).congr_of_eventuallyEq
  filter_upwards [hd] with x hx
  exact (hx.hasDerivAt.add (tc_quadratic_deriv c t x)).deriv

private theorem tc_near_peak {G : ℕ → ℝ → ℝ} {t b : ℝ} (hb : b < 0)
    (hstat : ∀ᶠ i in atTop, deriv (G i) t = 0)
    (hd : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (G p.1) p.2 ∧ DifferentiableAt ℝ (deriv (G p.1)) p.2)
    (hlim : Tendsto (fun p : ℕ × ℝ => deriv (deriv (G p.1)) p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 b)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      G p.1 p.2 + c*(p.2-t)^2 ≤ G p.1 t := by
  let c := -b/4
  let H (i : ℕ) (x : ℝ) := G i x + c*(x-t)^2
  have hstat' : ∀ᶠ i in atTop, deriv (H i) t = 0 := by
    have ht : Tendsto (fun i : ℕ => (i,t)) atTop (atTop ×ˢ 𝓝 t) :=
      tendsto_id.prodMk tendsto_const_nhds
    filter_upwards [ht.eventually hd,hstat] with i hi hs
    simpa only [hs, sub_self, mul_zero, add_zero] using
      (hi.1.hasDerivAt.add (tc_quadratic_deriv c t t)).deriv
  have hneg : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (H p.1) p.2 ∧ DifferentiableAt ℝ (deriv (H p.1)) p.2 ∧
      deriv (deriv (H p.1)) p.2 < 0 := by
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hd
    have hQ' : ∀ᶠ s in 𝓝 t, ∀ᶠ x in 𝓝 s, Q x := eventually_eventually_nhds.mpr hQ
    filter_upwards [hP.prod_mk hQ',hd,hlim.eventually_lt_const
      (show b < -(2*c) by unfold c; linarith)] with p hp h hlt
    have h2 := tc_quadratic_second (c := c) (t := t)
      (hp.2.mono (fun _ hx => (hPQ hp.1 hx).1)) h.2
    refine ⟨h.1.add (tc_quadratic_deriv c t _).differentiableAt, h2.differentiableAt, ?_⟩
    rw [h2.deriv]
    linarith only [hlt]
  refine ⟨c,by unfold c; linarith only [hb], ?_⟩
  filter_upwards [eventual_strict_peak hstat' hneg] with p hp
  by_cases he : p.2 = t
  · simp [he]
  · simpa only [H,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,add_zero] using (hp he).le

theorem tc_uniform_peak_quadratic {F : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {t b : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ s ∈ Icc (0:ℝ) 1, s ≠ t → s ≠ 1-t → F s < F t)
    (hlim : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (fun p : ℕ × ℝ => G p.1 p.2)
      (atTop ×ˢ 𝓝[Icc (0:ℝ) 1] s) (𝓝 (F s)))
    (hsym : ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1, G i (1-s) = G i s)
    (hstat : ∀ᶠ i in atTop, deriv (G i) t = 0)
    (hb : b < 0)
    (hd : ∀ᶠ p : ℕ × ℝ in atTop ×ˢ 𝓝 t,
      DifferentiableAt ℝ (G p.1) p.2 ∧ DifferentiableAt ℝ (deriv (G p.1)) p.2)
    (hlim' : Tendsto (fun p : ℕ × ℝ => deriv (deriv (G p.1)) p.2)
      (atTop ×ˢ 𝓝 t) (𝓝 b)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      G n s ≤ G n t - δ * tcPeakSq t s := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[>] (0:ℝ)
  have hc : Continuous (tcPeakSq t) := by unfold tcPeakSq; fun_prop
  have hl : Tendsto (fun n => G n t) atTop (𝓝 (F t)) :=
    (hlim t (Ioo_subset_Icc_self ht)).comp
      (tendsto_id.prodMk (tendsto_const_nhdsWithin (Ioo_subset_Icc_self ht)))
  obtain ⟨c,hc₀,hnear⟩ := tc_near_peak hb hstat hd hlim'
  have hind : Tendsto (fun p : ℕ × ℝ => p.1) l atTop := tendsto_fst
  have hcoef : Tendsto (fun p : ℕ × ℝ => p.2) l (𝓝 (0:ℝ)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hnear' : ∀ᶠ p : (ℕ × ℝ) × ℝ in l ×ˢ 𝓝 t,
      G p.1.1 p.2 ≤ G p.1.1 t - p.1.2 * tcPeakSq t p.2 := by
    have h : Tendsto (fun p : (ℕ × ℝ) × ℝ => (p.1.1,p.2))
        (l ×ˢ 𝓝 t) (atTop ×ˢ 𝓝 t) := (hind.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [h.eventually hnear, (hcoef.eventually_lt_const hc₀).prod_inl (𝓝 t)]
      with p hp hpc
    rw [le_sub_iff_add_le]
    exact le_trans (add_le_add le_rfl
      (mul_le_mul hpc.le (min_le_left _ _) (tcPeakSq_nonneg _ _) hc₀.le)) hp
  have hall : ∀ᶠ p in l, ∀ s ∈ Icc (0:ℝ) 1, s ∈ Icc (0:ℝ) 1 →
      G p.1 s ≤ G p.1 t - p.2 * tcPeakSq t s := by
    apply eventually_forall_compact isCompact_Icc
    intro s hs
    by_cases he : s = t
    · subst s
      exact hnear'.mono (fun _ hp _ => hp)
    by_cases he' : s = 1-t
    · subst s
      have hmirror : Tendsto (fun p : (ℕ × ℝ) × ℝ => (p.1,1-p.2))
          (l ×ˢ 𝓝 (1-t)) (l ×ˢ 𝓝 t) := by
        apply tendsto_fst.prodMk
        simpa only [sub_sub_cancel] using (tendsto_snd (f := l) (g := 𝓝 (1-t))).const_sub 1
      filter_upwards [hmirror.eventually hnear', (hind.eventually hsym).prod_inl (𝓝 (1-t))]
        with p hp hp' hp''
      simpa only [hp' _ hp'',tcPeakSq_mirror] using hp
    · let m := 𝓝[Icc (0:ℝ) 1] s
      have h : Tendsto (fun p : (ℕ × ℝ) × ℝ => (p.1.1,p.2))
          (l ×ˢ m) (atTop ×ˢ m) := (hind.comp tendsto_fst).prodMk tendsto_snd
      have hd' : Tendsto (fun p : (ℕ × ℝ) × ℝ => tcPeakSq t p.2)
          (l ×ˢ m) (𝓝 (tcPeakSq t s)) := (hc.continuousWithinAt.tendsto).comp tendsto_snd
      have hgap := ((hlim s hs).comp h).eventually_lt
        (((hl.comp hind).comp tendsto_fst).sub ((hcoef.comp tendsto_fst).mul hd'))
        (by simpa only [zero_mul,sub_zero] using hmax s hs he he')
      obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hgap
      filter_upwards [hP.prod_mk (eventually_nhdsWithin_iff.mp hQ)] with p hp hmem
      exact (hPQ hp.1 (hp.2 hmem)).le
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hall
  obtain ⟨δ,hδ,hδ'⟩ := (hQ.and self_mem_nhdsWithin).exists
  exact ⟨δ,hδ',hP.mono fun _ hi s hs => hPQ hi hδ s hs hs⟩

theorem tc_peak_gap_of_quadratic {δ ε s t A B : ℝ} (hδ : 0 ≤ δ)
    (hb : A ≤ B - δ * tcPeakSq t s) (h₁ : ε ≤ |s-t|) (h₂ : ε ≤ |s-(1-t)|)
    (hε : 0 ≤ ε) : A ≤ B - δ*ε^2 := by
  refine hb.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hδ) _)
  exact le_min (sq_le_sq.mpr ((abs_of_nonneg hε).trans_le h₁))
    (sq_le_sq.mpr ((abs_of_nonneg hε).trans_le h₂))

def PeakWitness.movingCurve {g : ℂ → ℂ} {q u : ℝ} {z : ℂ}
    (h : PeakWitness g q u z) (w : ℂ) := movePoint z w ∘ h.curve

/-- The same winding-one contour can be followed in every degree.
Its two peak parameters stay fixed while the saddle nodes vary. -/
theorem PeakWitness.move_quadratic {g : ℂ → ℂ} {G : ℕ → ℂ → ℂ} {q u : ℝ} {Q : ℕ → ℝ}
    {z : ℂ} {w : ℕ → ℂ} (h : PeakWitness g q u z) (hw : Tendsto w atTop (𝓝 z))
    (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hG : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) (ball 0 1))
    (hl : TendstoLocallyUniformlyOn G g atTop (ball 0 1))
    (hconj : ∀ᶠ i in atTop, ∀ x ∈ ball (0:ℂ) 1, G i (conj x) = conj (G i x))
    (hQ : Tendsto Q atTop (𝓝 q))
    (he : ∀ᶠ i in atTop, w i * deriv (G i) (w i) = (Q i:ℂ)) :
    ∃ t δ : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ t ≠ 1-t ∧ h.curve t = z ∧ 0 < δ ∧
      ∀ᶠ i in atTop,
      OneTurn (h.movingCurve (w i)) ∧ ContDiffOn ℝ 1 (h.movingCurve (w i)) (Icc 0 1) ∧
      h.movingCurve (w i) t = w i ∧ h.movingCurve (w i) (1-t) = conj (w i) ∧
      ∀ s ∈ Icc (0:ℝ) 1, cost (G i) (Q i) (h.movingCurve (w i) s) ≤
        cost (G i) (Q i) (w i) - δ * tcPeakSq t s := by
  obtain ⟨hc,hd,hs,t,ht,hz,hpos,_,hp,_,_,hm⟩ := h.curve_spec
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  have hne : t ≠ 1-t := by
    intro heq
    have he' := hs t ht'
    rw [← heq,hz] at he'
    have hi := congrArg Complex.im he'
    rw [Complex.conj_im] at hi
    linarith
  let C (i : ℕ) := h.movingCurve (w i)
  have hc' : ∀ᶠ i in atTop, OneTurn (C i) := hc.movePoint_eventually hpos hw
  have hs' (i : ℕ) (s : ℝ) (hs₀ : s ∈ Icc (0:ℝ) 1) :
      C i (1-s) = conj (C i s) := by
    simp only [C,movingCurve,Function.comp_apply,hs s hs₀,movePoint_conj]
  have hct (i : ℕ) : C i t = w i := by
    simp only [C,movingCurve,Function.comp_apply,hz,movePoint_self hpos]
  have hsym : ∀ᶠ i in atTop, ∀ s ∈ Icc (0:ℝ) 1,
      cost (G i) (Q i) (C i (1-s)) = cost (G i) (Q i) (C i s) := by
    filter_upwards [hc',hconj] with i hi hh s hst
    rw [hs' i s hst,cost,cost,hh _ (mem_ball_zero_iff.mpr (hi.disk s hst).2)]
    simp
  have hstat : ∀ᶠ i in atTop, deriv (fun s => cost (G i) (Q i) (C i s)) t = 0 := by
    filter_upwards [hG,he,hc'] with i ha hh hi
    have hdiff : ContDiffAt ℝ 2 (C i) t := contDiffAt_movePoint hp.1 _ _
    exact cost_first_zero (ha _ (mem_ball_zero_iff.mpr (hi.disk _ ht').2))
      (hdiff.differentiableAt (by decide)) (hi.ne_zero ht') (by rw [hct,hh])
  obtain ⟨hder,hlim⟩ := move_cost_second hpos hw hg hG hl hQ hp.1
    (hc.ne_zero ht') (hc.disk _ ht').2
  have hm' : ∀ s ∈ Icc (0:ℝ) 1, s ≠ t → s ≠ 1-t → cost g q (h.curve s) <
      cost g q (h.curve t) := by rw [hz]; exact hm
  obtain ⟨δ,hδ,hgap⟩ := tc_uniform_peak_quadratic (F := fun s => cost g q (h.curve s))
    (G := fun i s => cost (G i) (Q i) (C i s)) ht hm'
    (move_cost_limit hg hl hQ hc hpos hw) hsym hstat hp.2.2.2 hder hlim
  refine ⟨t,δ,ht,hne,hz,hδ,?_⟩
  filter_upwards [hc',hgap] with i hi hgi
  exact ⟨hi,contDiffOn_movePoint hd _ _,hct i,(hs' i t ht').trans (congrArg _ (hct i)),
    by simpa only [hct] using hgi⟩
end Hopkins
