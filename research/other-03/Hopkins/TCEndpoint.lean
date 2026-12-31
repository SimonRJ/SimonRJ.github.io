import Hopkins.TCReduction

/-! # A separation theorem for the maximum of the actual character rows -/
noncomputable section
namespace Hopkins
open Filter Topology MeasureTheory OPAC038 OPAC038.Singletons

/-- Open. Core-only estimates, without any saddle or sign data. -/
def CoreEstimate [Palette] : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
    (∀ i, f i ∈ columns (m i)) → TypicalSequence q L j m f →
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∀ D : ℝ, 0 < D →
    ∃ᶠ i in atTop, CoreTest (atLayout q L j (m i)) L (m i) (f i) ε η B D

/-- The eight-variable estimate proved by tail_estimate in TCFinish. -/
def TailEstimate [Palette] : Prop :=
  ∀ q ≥ 1, ∀ L ≥ 3, ∀ j ≥ 2, ∀ x : ℕ → ℝ, ∀ u v : ℝ,
    ∀ m : ℕ → ℕ, StrictMono m → ∀ f : ℕ → ℕ → ℕ,
      (∀ i, f i ∈ columns (m i)) → ProfileLimit (stretch Limit.alpha) x m f →
      ∀ (a b : ℂ) (z w : ℕ → ℂ) (d : ℝ),
        MovingSignData x q L j u v m f a b z w d →
        ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 1 ≤ C ∧ ∀ᶠ i in atTop,
          ∃ W K, TailTest (atLayout q L j (m i)) L (f i) ρ C (d/|d|)
            (tcTarget q L j (m i) (f i) (z i) (w i)) W K

theorem frequent_margin_of_separate [Palette] (hc : CoreEstimate) (ht : TailEstimate)
    {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {q L j : ℕ}
    {u v : ℝ} {a b : ℂ} {z w : ℕ → ℂ} {d : ℝ}
    (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j)
    (hm : StrictMono m) (hf : ∀ i, f i ∈ columns (m i))
    (hp : TypicalSequence q L j m f) (hl : ProfileLimit (stretch Limit.alpha) x m f)
    (h : MovingSignData x q L j u v m f a b z w d) :
    FrequentMargin h := by
  obtain ⟨ρ,C,hρ,hρ',hC,hT⟩ := ht q hq L hL j hj x u v m hm f hf hl a b z w d h
  obtain ⟨D,hD,hP⟩ := tc_target_lower hq hL hj hm hl h
  obtain ⟨F,hF,hcap⟩ := tc_column_cap hq hL hj hm hl
  obtain ⟨c,hc',hρc⟩ := tc_disk_slack hρ'
  obtain ⟨ε,hε,η,hη,B,hB,hcomb⟩ := tc_separate (g := limitPhase x (1-1/(j:ℝ)))
    (g' := limitPhase x (1-1/(j:ℝ))) (q := q + 1/(j:ℝ)) (q' := (q:ℝ))
    (u := u) (v := v) (s := a) (s' := b) hρ hc' hρc hF hC
  have hr := (paper_layout_rank_grows q hq L hL j hj).comp hm.tendsto_atTop
  have hsmall := (tendsto_one_div_atTop_nhds_zero_nat.comp hr).eventually_lt_const hη
  have hcore := hc q hq L hL j hj m hm f hf hp ε hε η hη B hB D hD
  have hlen := hm.tendsto_atTop.eventually (tc_length_eventually hq hL hj)
  have hev := hT.and (hP.and (hcap.and (hsmall.and (hlen.and
    ((hr.eventually (eventually_ge_atTop 32)).and
    (hm.tendsto_atTop.eventually (eventually_gt_atTop 0)))))))
  apply (hcore.and_eventually hev).mono
  rintro i ⟨hi,⟨W,K,hTi⟩,hPi,hFi,hsi,hli,hri,hni⟩
  have hcol := (mem_columns _ _).mp (hf i)
  have htail : paperTailDegree q L j (m i) ≤ f i 1 := by have := (hp i).1; omega
  have hr' : (32:ℝ) ≤ paperRank q L j (m i) := by
    change 32 ≤ paperRank q L j (m i) at hri
    exact_mod_cast hri
  exact hcomb h.left h.right hL hni htail hr' hli hsi.le hcol.2.1
    ((tc_parts_weight _ _).trans_eq hcol.2.2) hFi hPi hTi hi

theorem fixed_margin_of_separate [Palette] (hc : CoreEstimate) (ht : TailEstimate) : FixedMargin := by
  intro q hq L hL j hj
  refine Eventually.of_forall ?_
  intro ω u v h hne m hm f hf hp hl
  obtain ⟨a,b,z,w,d,hs⟩ := moving_signed_multiplier hq hL hj h hne hm hl
  exact ⟨a,b,z,w,d,hs,frequent_margin_of_separate hc ht hq hL hj hm hf hp hl hs⟩

attribute [local instance] Palette.one in
theorem trace_limit_of_separate (hc : CoreEstimate) (ht : TailEstimate) :
    Tendsto traceMaximum atTop (𝓝 1) :=
  trace_limit_of_margin (fixed_margin_of_separate hc ht)

attribute [local instance] Palette.one in
theorem exceeds_of_separate (hc : CoreEstimate) (ht : TailEstimate) :
    ∀ᶠ n in atTop, 1 - 1 / Real.exp 1 < traceMaximum n :=
  (trace_limit_of_separate hc ht).eventually_const_lt
    (sub_lt_self _ (one_div_pos.mpr (Real.exp_pos _)))

attribute [local instance] Palette.one in
theorem supremum_of_separate (hc : CoreEstimate) (ht : TailEstimate) :
    IsLUB degreeMaxima 1 ∧ sSup degreeMaxima = 1 ∧ 1 ∉ degreeMaxima := by
  have hu : IsLUB degreeMaxima 1 := by
    constructor
    · rintro _ ⟨n,rfl⟩
      exact (traceMaximum_sandwich (Nat.succ_pos n)).2.2.le
    · intro b hb
      apply le_of_tendsto ((trace_limit_of_separate hc ht).comp (tendsto_add_atTop_nat 1))
      exact Eventually.of_forall fun n => hb (show traceMaximum (n+1) ∈ degreeMaxima from ⟨n,rfl⟩)
  exact ⟨hu,hu.csSup_eq (Set.range_nonempty _),one_not_attained⟩

end Hopkins
