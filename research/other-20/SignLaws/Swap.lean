import SignLaws.SignCount
import SignLaws.AltEdge

/-!
# Both parities

Replacing one cycle of length two by two fixed points changes the parity of a
permutation, but it moves the scaled cycle numbers by a vanishing amount. So a lower
bound for the share of a sign among all classes gives the same lower bound among the
even classes.
-/
noncomputable section
open MeasureTheory Filter Topology OPAC038 OPAC038.Singletons OPAC038.SignCharacter Hopkins
open OPAC038.CycleWeights OPAC038.SignRow
open scoped Classical
namespace SignLaws
attribute [local instance] Palette.one

/-- One cycle of length two becomes two fixed points. -/
def swap (f : ℕ → ℕ) : ℕ → ℕ := fun k => if k = 1 then f 1 + 2 else if k = 2 then f 2 - 1 else f k

theorem swap_add (g : ℕ → ℕ) :
    swap (CycleWeights.add 2 g) = CycleWeights.add 1 (CycleWeights.add 1 g) := by
  funext k
  unfold swap CycleWeights.add put
  by_cases h1 : k = 1
  · subst h1; simp
  · by_cases h2 : k = 2
    · subst h2; simp
    · simp [h1,h2]

theorem exists_add {n : ℕ} (hn : 2 ≤ n) {f : ℕ → ℕ} (hf : f ∈ columns n) (h : 1 ≤ f 2) :
    ∃ g, OPAC038.Profile (n-2) g ∧ f = CycleWeights.add 2 g := by
  have m : f ∈ (rows n).filter (fun g => 2 ≤ 2 * g 2) :=
    Finset.mem_filter.mpr ⟨CycleWeights.mem.mpr ((mem_columns n f).mp hf),by omega⟩
  rw [inserted (by omega) hn] at m
  obtain ⟨g,hg,e⟩ := Finset.mem_image.mp m
  exact ⟨g,CycleWeights.mem.mp hg,e.symm⟩

theorem swap_columns {n : ℕ} (hn : 2 ≤ n) {f : ℕ → ℕ} (hf : f ∈ columns n) (h : 1 ≤ f 2) :
    swap f ∈ columns n ∧ signNeg n (swap f) = !signNeg n f := by
  obtain ⟨g,hg,rfl⟩ := exists_add hn hf h
  have a : OPAC038.Profile (n-1) (CycleWeights.add 1 g) :=
    Hook.add_profile le_rfl (by omega) (by rw [Nat.sub_sub]; exact hg)
  have b := Hook.add_profile le_rfl (by omega : 1 ≤ n) a
  rw [swap_add]
  refine ⟨(mem_columns n _).mpr b,?_⟩
  have p1 := Hook.parts_add le_rfl (by omega : 1 ≤ n) a
  have p2 := Hook.parts_add (n := n-1) (f := g) le_rfl (by omega) (by rw [Nat.sub_sub]; exact hg)
  have p3 := Hook.parts_add (by omega : 1 ≤ 2) hn hg
  rw [Nat.sub_sub] at p2
  norm_num at p2
  have small : OPAC038.parts (n-2) g ≤ n-2 := (parts_le_weight _ _).trans_eq hg.2.2
  unfold signNeg
  rw [p1,p2,p3]
  by_cases c : (n - (OPAC038.parts (n-2) g + 1)) % 2 = 1
  · rw [decide_eq_true c,decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false c,decide_eq_true (by omega)]; rfl

theorem swap_inj {f g : ℕ → ℕ} (hf : 1 ≤ f 2) (hg : 1 ≤ g 2) (h : swap f = swap g) : f = g := by
  funext k
  have := congrFun h k
  unfold swap at this
  by_cases h1 : k = 1
  · subst h1; simpa using this
  · by_cases h2 : k = 2
    · subst h2
      simp only [h1,if_false,if_true] at this
      omega
    · simpa [h1,h2] using this

/-- The limit of a sequence of columns does not change. -/
theorem swap_limit {α : ℝ} (hα : 0 < α) {x : ℕ → ℝ} {m : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (h : ProfileLimit (rootScale α) x m f) :
    ProfileLimit (rootScale α) x m (fun i => swap (f i)) := by
  have grow : Tendsto (fun i => rootScale α (m i)) atTop atTop :=
    (Limit.grow_sqrt.comp hm).atTop_div_const hα
  have near (i k : ℕ) : |(swap (f i) k : ℝ) - f i k| ≤ 2 := by
    unfold swap
    by_cases h1 : k = 1
    · subst h1; simp
    · by_cases h2 : k = 2
      · subst h2
        simp only [h1,if_false,if_true]
        rcases Nat.eq_zero_or_pos (f i 2) with z | z
        · rw [z]; norm_num
        · rw [Nat.cast_sub z]; norm_num
      · simp [h1,h2]
  have s0 (i : ℕ) : 0 ≤ rootScale α (m i) := div_nonneg (Real.sqrt_nonneg _) hα.le
  have small : Tendsto (fun i => 2 / rootScale α (m i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  have diff (i k : ℕ) : |(swap (f i) k : ℝ) / rootScale α (m i) - f i k / rootScale α (m i)| ≤
      2 / rootScale α (m i) := by
    rw [← sub_div,abs_div,abs_of_nonneg (s0 i)]
    exact div_le_div_of_nonneg_right (near i k) (s0 i)
  obtain ⟨h1,C,hC⟩ := h
  constructor
  · intro k hk
    have := (squeeze_zero_norm (fun i => diff i k) small).add (h1 k hk)
    rw [zero_add] at this
    simpa using this
  · obtain ⟨D,hD⟩ := small.bddAbove_range
    refine ⟨C+D,fun i k => ?_⟩
    have a := (abs_le.mp (diff i k)).2
    have b := hD (Set.mem_range_self i)
    have c := hC i k
    linarith

theorem mass_rows (n : ℕ) (P : (ℕ → ℕ) → Prop) :
    columnMass n P = (((rows n).filter P).card : ℝ) / p n := by
  unfold columnMass
  have := filter_rows n (fun f => decide (P f))
  simp only [decide_eq_true_eq] at this
  rw [← this]

theorem mass_classes (n : ℕ) (P : (ℕ → ℕ) → Prop) :
    columnMass n P = (Nat.card {C : Classes n // P (profile (representative C))} : ℝ) / p n := by
  unfold columnMass
  have := count_classes n (fun f => decide (P f))
  simp only [decide_eq_true_eq] at this
  rw [this]

/-- A sign is at least as frequent among the even classes, up to a small error. -/
theorem side_even (neg : Bool) {q L j : ℕ} (hq : 1 ≤ q) (hL : 3 ≤ L) (hj : 2 ≤ j) {b : ℝ}
    (hb : b < model.real (Side neg q L j)) :
    ∀ᶠ n in atTop, b/2 < (evens n (Signed neg q L j n) : ℝ) / p n := by
  let V := Signed neg q L j
  let typ := prepared Tilt.ExactDegree.excluded q L j
  let typ' (n : ℕ) (f : ℕ → ℕ) : Prop := (typ n f ∧ 1 ≤ f 2) ∧ typ n (swap f)
  have t0 : Tendsto (fun n => columnMass n (fun f => ¬ typ n f)) atTop (𝓝 0) :=
    paper_prepared q L j hj
  have z0 : Tendsto (fun n => columnMass n (fun f => ¬ 1 ≤ f 2)) atTop (𝓝 0) := by
    refine noTwo_limit.congr fun n => ?_
    rw [mass_classes,Limit.total_eq,noTwo]
    simp only [not_le,Nat.lt_one_iff]
  have bad : Tendsto (fun n => columnMass n (fun f => ¬ typ' n f)) atTop (𝓝 0) := by
    have up := (t0.add z0).add t0
    simp only [add_zero] at up
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
      (Eventually.of_forall fun n => by unfold columnMass; positivity) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [mass_rows]
    rw [← add_div,← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Nat.cast_add,← Nat.cast_add]
    apply Nat.cast_le.mpr
    let E := (rows n).filter fun f => 1 ≤ f 2 ∧ ¬ typ n (swap f)
    have e1 : (rows n).filter (fun f => ¬ typ' n f) ⊆
        ((rows n).filter (fun f => ¬ typ n f) ∪ (rows n).filter (fun f => ¬ 1 ≤ f 2)) ∪ E := by
      intro f hf
      obtain ⟨a,c⟩ := Finset.mem_filter.mp hf
      simp only [E,Finset.mem_union,Finset.mem_filter]
      by_cases x : typ n f
      · by_cases y : 1 ≤ f 2
        · exact Or.inr ⟨a,y,fun z => c ⟨⟨x,y⟩,z⟩⟩
        · exact Or.inl (Or.inr ⟨a,y⟩)
      · exact Or.inl (Or.inl ⟨a,x⟩)
    have e2 : E.card ≤ ((rows n).filter fun f => ¬ typ n f).card := by
      refine Finset.card_le_card_of_injOn swap ?_ ?_
      · intro f hf
        obtain ⟨a,c,d⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
        have col := (swap_columns hn ((mem_columns n f).mpr (CycleWeights.mem.mp a)) c).1
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨CycleWeights.mem.mpr ((mem_columns n _).mp col),d⟩)
      · intro f hf g hg h
        exact swap_inj (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).2.1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2.1 h
    have c1 := Finset.card_le_card e1
    have c2 := Finset.card_union_le ((rows n).filter (fun f => ¬ typ n f) ∪
      (rows n).filter (fun f => ¬ 1 ≤ f 2)) E
    have c3 := Finset.card_union_le ((rows n).filter (fun f => ¬ typ n f))
      ((rows n).filter (fun f => ¬ 1 ≤ f 2))
    convert c1.trans (c2.trans (add_le_add c3 e2))
  have main := count_transfer (X := exponentialX)
    (V := fun n f => (V n f ∧ V n (swap f)) ∧ 1 ≤ f 2) (typ := typ')
    Limit.alpha_pos paper_partition_ratio law_one bad (S := Side neg q L j) (by
      have key := side_input neg hq hL hj
      rw [stretch_one] at key
      filter_upwards [key] with ω h hω m hm f hf ht hl
      have hm' := hm.tendsto_atTop
      have col : ∀ᶠ i in atTop, swap (f i) ∈ columns (m i) := by
        filter_upwards [hm'.eventually_ge_atTop 2] with i hi
        exact (swap_columns hi (hf i) (ht i).1.2).1
      obtain ⟨N,hN⟩ := eventually_atTop.mp col
      have one := h hω m hm f hf (fun i => (ht i).1.1) hl
      have lim := swap_limit Limit.alpha_pos hm' hl
      have two := h hω (fun i => m (i+N)) (hm.comp (strictMono_id.add_const N))
        (fun i => swap (f (i+N))) (fun i => hN _ (Nat.le_add_left N i)) (fun i => (ht (i+N)).2)
        ⟨fun k hk => (lim.1 k hk).comp (tendsto_add_atTop_nat N),
          lim.2.imp fun C hC i k => hC (i+N) k⟩
      have two' : ∀ᶠ i in atTop, V (m i) (swap (f i)) := by
        have := (tendsto_sub_atTop_nat N).eventually two
        filter_upwards [this,eventually_ge_atTop N] with i hi hN'
        rwa [Nat.sub_add_cancel hN'] at hi
      exact (one.and two').and (Eventually.of_forall fun i => (ht i).1.2)) hb
  filter_upwards [main,eventually_ge_atTop 2] with n hn n2
  rw [mass_rows] at hn
  let F := (rows n).filter fun f => (V n f ∧ V n (swap f)) ∧ 1 ≤ f 2
  let E := evenSet n (V n)
  have pp := Limit.positive_p n
  have c1 : (F.filter fun f => signNeg n f = false).card ≤ E.card := by
    apply Finset.card_le_card
    intro f hf
    obtain ⟨a,s⟩ := Finset.mem_filter.mp hf
    obtain ⟨r,v,_⟩ := Finset.mem_filter.mp a
    exact mem_evens.mpr ⟨r,s,v.1⟩
  have c2 : (F.filter fun f => ¬ signNeg n f = false).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn swap ?_ ?_
    · intro f hf
      obtain ⟨a,s⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hf)
      obtain ⟨r,v,y⟩ := Finset.mem_filter.mp a
      obtain ⟨c,sg⟩ := swap_columns n2 ((mem_columns n f).mpr (CycleWeights.mem.mp r)) y
      refine Finset.mem_coe.mpr (mem_evens.mpr ⟨CycleWeights.mem.mpr ((mem_columns n _).mp c),?_,v.2⟩)
      rw [sg]; simpa using s
    · intro f hf g hg h
      have a := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hf)).1).2.2
      have b := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).1).2.2
      exact swap_inj a b h
  have total := Finset.filter_card_add_filter_neg_card_eq_card (s := F) (fun f => signNeg n f = false)
  have bound : (F.card:ℝ) ≤ 2 * E.card := by
    have : F.card ≤ 2 * E.card := by omega
    exact_mod_cast this
  replace hn : b < (F.card:ℝ)/p n := by convert hn
  change b/2 < (E.card:ℝ)/p n
  rw [lt_div_iff₀ pp] at hn ⊢
  linarith

end SignLaws
