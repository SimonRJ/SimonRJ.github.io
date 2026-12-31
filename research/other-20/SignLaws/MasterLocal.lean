import SignLaws.MasterCell

/-!
# Integrands with a limit in every cell

`Local` collects what is needed of a sequence of integrands: in every cell the rescaled
integrand has an integrable bound and a limit, the limit vanishes except in the balanced
cells, and there its integral is real with a fixed sign. The property is kept when two
groups of nodes are put together and when a bounded factor with positive limits is added.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset Filter Topology

variable {N a b : ℕ} {R : ℕ → ℝ}

structure Local (side : Fin N → Bool → ℝ) (v : Fin N → ℝ) (R : ℕ → ℝ)
    (bal : (Fin N → Bool) → Prop) (e : ℝ) (Φ : ℕ → (Fin N → ℝ) → ℂ) : Prop where
  sides : Sides side
  speed : ∀ j, 0 < v j
  some : ∃ σ, bal σ
  integrable : ∀ᶠ i in atTop, Integrable (Φ i) (cube N)
  dominate : ∀ σ, ∃ D : (Fin N → ℝ) → ℝ, Integrable D ∧
    ∀ᶠ i in atTop, ∀ x, ‖piece side v (R i) σ (Φ i) x‖ ≤ D x
  limit : ∀ σ, ∃ L : (Fin N → ℝ) → ℂ,
    (∀ x, Tendsto (fun i => piece side v (R i) σ (Φ i) x) atTop (𝓝 (L x))) ∧
    (¬ bal σ → ∀ x, L x = 0) ∧ (bal σ → ∃ κ : ℝ, 0 < e*κ ∧ (∫ x, L x) = κ)

variable {side : Fin N → Bool → ℝ} {v : Fin N → ℝ} {bal : (Fin N → Bool) → Prop} {e : ℝ}
  {Φ : ℕ → (Fin N → ℝ) → ℂ}

theorem Local.total (h : Local side v R bal e Φ) (hR : Tendsto R atTop atTop) (he : e = 1 ∨ e = -1) :
    (∃ V : ℝ, 0 < V ∧ Tendsto (fun i => ∫ y, Φ i y ∂cube N) atTop (𝓝 ((e*V:ℝ):ℂ))) ∧
    ∃ C : ℝ, ∀ᶠ i in atTop, (∫ y, ‖Φ i y‖ ∂cube N) ≤ C := by
  classical
  have r0 := hR.eventually (eventually_gt_atTop 0)
  choose D hD hb using h.dominate
  choose L hL hz hv using h.limit
  constructor
  · let κ := fun σ => if s : bal σ then Classical.choose (hv σ s) else 0
    have hκ (σ) : (∫ x, L σ x) = (κ σ:ℂ) := by
      by_cases s : bal σ
      · simp only [κ,s,dif_pos]
        exact (Classical.choose_spec (hv σ s)).2
      · simp only [κ,s,dif_neg,not_false_iff,Complex.ofReal_zero]
        simp only [hz σ s,integral_zero]
    have pos (σ) (s : bal σ) : 0 < e*κ σ := by
      simp only [κ,s,dif_pos]
      exact (Classical.choose_spec (hv σ s)).1
    have nn (σ) : 0 ≤ e*κ σ := by
      by_cases s : bal σ
      · exact (pos σ s).le
      · simp [κ,s]
    refine ⟨∑ σ, e*κ σ,?_,?_⟩
    · obtain ⟨σ,s⟩ := h.some
      exact sum_pos' (fun σ _ => nn σ) ⟨σ,mem_univ _,pos σ s⟩
    · have ee : e*e = 1 := by rcases he with q | q <;> rw [q] <;> norm_num
      have : ((e*∑ σ, e*κ σ:ℝ):ℂ) = ∑ σ, ∫ x, L σ x := by
        rw [mul_sum]
        simp only [← mul_assoc,ee,one_mul,hκ]
        push_cast; rfl
      rw [this]
      have l (σ) : Tendsto (fun i => ∫ x, piece side v (R i) σ (Φ i) x) atTop (𝓝 (∫ x, L σ x)) := by
        refine tendsto_integral_filter_of_dominated_convergence (D σ) ?_ ?_ (hD σ)
          (Eventually.of_forall (hL σ))
        · filter_upwards [h.integrable,r0] with i hi hr
          exact ((split_cube h.sides h.speed hr hi).1 σ).aestronglyMeasurable
        · filter_upwards [hb σ] with i hi
          exact Eventually.of_forall hi
      refine (tendsto_finset_sum univ fun σ _ => l σ).congr' ?_
      filter_upwards [h.integrable,r0] with i hi hr
      exact (split_cube h.sides h.speed hr hi).2.symm
  · refine ⟨∑ σ, ∫ x, D σ x,?_⟩
    filter_upwards [h.integrable,r0,eventually_all.mpr hb] with i hi hr hq
    rw [split_norm h.sides h.speed hr hi]
    refine sum_le_sum fun σ _ => ?_
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hD σ)
      (Eventually.of_forall (hq σ))

theorem piece_mul (side : Fin N → Bool → ℝ) (v : Fin N → ℝ) (r : ℝ) (σ : Fin N → Bool)
    (F G : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) :
    piece side v r σ (fun y => F y * G y) x = piece side v r σ F x * G (spot side v r σ x) := by
  unfold piece
  by_cases h : spot side v r σ x ∈ cell side σ
  · simp only [Set.indicator_of_mem h,Complex.real_smul]; ring
  · simp only [Set.indicator_of_not_mem h,smul_zero,zero_mul]

theorem piece_off {F : (Fin N → ℝ) → ℂ} {r : ℝ} {σ : Fin N → Bool} {x : Fin N → ℝ}
    (h : spot side v r σ x ∉ cell side σ) : piece side v r σ F x = 0 := by
  unfold piece; rw [Set.indicator_of_not_mem h,smul_zero]

/-- A bounded factor with positive limits in the balanced cells. -/
theorem Local.mul (h : Local side v R bal e Φ) {F : ℕ → (Fin N → ℝ) → ℂ} {B : ℝ}
    (hm : ∀ᶠ i in atTop, AEStronglyMeasurable (F i) (cube N))
    (hB : ∀ᶠ i in atTop, ∀ y, (∀ j, y j ∈ Set.Icc (0:ℝ) 1) → ‖F i y‖ ≤ B)
    (hl : ∀ σ, bal σ → ∃ c : ℝ, 0 < c ∧ ∀ x,
      Tendsto (fun i => F i (spot side v (R i) σ x)) atTop (𝓝 (c:ℂ))) :
    Local side v R bal e (fun i y => Φ i y * F i y) := by
  have on {i : ℕ} (hi : ∀ y, (∀ j, y j ∈ Set.Icc (0:ℝ) 1) → ‖F i y‖ ≤ B) (σ x) :
      ‖piece side v (R i) σ (fun y => Φ i y * F i y) x‖ ≤
        ‖piece side v (R i) σ (Φ i) x‖ * |B| := by
    rw [piece_mul,norm_mul]
    by_cases q : spot side v (R i) σ x ∈ cell side σ
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (hi _ fun j => Set.Ioc_subset_Icc_self (q j).1).trans (le_abs_self _)
    · rw [piece_off q]; simp
  refine ⟨h.sides,h.speed,h.some,?_,?_,?_⟩
  · filter_upwards [h.integrable,hm,hB] with i a b c
    simpa only [mul_comm] using a.bdd_mul' (c := B) b (cube_ae.mono c)
  · intro σ
    obtain ⟨D,hD,hd⟩ := h.dominate σ
    refine ⟨fun x => D x * |B|,hD.mul_const _,?_⟩
    filter_upwards [hd,hB] with i a c x
    exact (on c σ x).trans (mul_le_mul_of_nonneg_right (a x) (abs_nonneg _))
  · intro σ
    obtain ⟨L,h1,h2,h3⟩ := h.limit σ
    by_cases s : bal σ
    · obtain ⟨c,hc,hx⟩ := hl σ s
      refine ⟨fun x => L x * (c:ℂ),fun x => ?_,fun q => absurd s q,fun _ => ?_⟩
      · simp only [piece_mul]
        exact (h1 x).mul (hx x)
      · obtain ⟨κ,k1,k2⟩ := h3 s
        refine ⟨κ*c,by rw [← mul_assoc]; exact mul_pos k1 hc,?_⟩
        rw [integral_mul_const,k2]; push_cast; rfl
    · refine ⟨fun _ => 0,fun x => ?_,fun _ _ => rfl,fun q => absurd q s⟩
      have z := ((h1 x).norm.mul_const |B|)
      rw [h2 s x,norm_zero,zero_mul] at z
      refine squeeze_zero_norm' ?_ z
      filter_upwards [hB] with i c
      exact on c σ x

/-! ### Two groups of nodes -/

def left (y : Fin (a+b) → ℝ) : Fin a → ℝ := y ∘ Fin.castAdd b
def right (y : Fin (a+b) → ℝ) : Fin b → ℝ := y ∘ Fin.natAdd a

def balance (p : (Fin a → Bool) → Prop) (q : (Fin b → Bool) → Prop) (σ : Fin (a+b) → Bool) : Prop :=
  p (σ ∘ Fin.castAdd b) ∧ q (σ ∘ Fin.natAdd a)

variable {s₁ : Fin a → Bool → ℝ} {s₂ : Fin b → Bool → ℝ} {v₁ : Fin a → ℝ} {v₂ : Fin b → ℝ}
  {r : ℝ}

theorem spot_left (σ : Fin (a+b) → Bool) (x : Fin (a+b) → ℝ) :
    left (spot (Fin.append s₁ s₂) (Fin.append v₁ v₂) r σ x) =
      spot s₁ v₁ r (σ ∘ Fin.castAdd b) (left x) := by
  funext j; simp [left,spot,Fin.append_left]

theorem spot_right (σ : Fin (a+b) → Bool) (x : Fin (a+b) → ℝ) :
    right (spot (Fin.append s₁ s₂) (Fin.append v₁ v₂) r σ x) =
      spot s₂ v₂ r (σ ∘ Fin.natAdd a) (right x) := by
  funext j; simp [right,spot,Fin.append_right]

theorem cell_append (σ : Fin (a+b) → Bool) (y : Fin (a+b) → ℝ) :
    y ∈ cell (Fin.append s₁ s₂) σ ↔
      left y ∈ cell s₁ (σ ∘ Fin.castAdd b) ∧ right y ∈ cell s₂ (σ ∘ Fin.natAdd a) := by
  simp only [cell,Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨fun j => ?_,fun j => ?_⟩
    · simpa [left,Fin.append_left] using h (Fin.castAdd b j)
    · simpa [right,Fin.append_right] using h (Fin.natAdd a j)
  · rintro ⟨h,h'⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [left,Fin.append_left] using h j
    · simpa [right,Fin.append_right] using h' j

theorem piece_append (σ : Fin (a+b) → Bool) (F : (Fin a → ℝ) → ℂ) (G : (Fin b → ℝ) → ℂ)
    (x : Fin (a+b) → ℝ) :
    piece (Fin.append s₁ s₂) (Fin.append v₁ v₂) r σ (fun y => F (left y) * G (right y)) x =
      tcGaussJoin (piece s₁ v₁ r (σ ∘ Fin.castAdd b) F) (piece s₂ v₂ r (σ ∘ Fin.natAdd a) G) x := by
  have w : (∏ j, Fin.append v₁ v₂ j * √r) = (∏ j, v₁ j * √r) * ∏ j, v₂ j * √r := by
    rw [Fin.prod_univ_add]; simp only [Fin.append_left,Fin.append_right]
  change _ = piece s₁ v₁ r _ F (left x) * piece s₂ v₂ r _ G (right x)
  unfold piece
  rw [w,← spot_left (s₂ := s₂) (v₂ := v₂),← spot_right (s₁ := s₁) (v₁ := v₁)]
  set y := spot (Fin.append s₁ s₂) (Fin.append v₁ v₂) r σ x
  have m := cell_append (s₁ := s₁) (s₂ := s₂) σ y
  by_cases p : left y ∈ cell s₁ (σ ∘ Fin.castAdd b)
  · by_cases q : right y ∈ cell s₂ (σ ∘ Fin.natAdd a)
    · rw [Set.indicator_of_mem (m.mpr ⟨p,q⟩),Set.indicator_of_mem p,Set.indicator_of_mem q]
      simp only [Complex.real_smul,mul_inv]; push_cast; ring
    · rw [Set.indicator_of_not_mem (fun h => q (m.mp h).2),Set.indicator_of_not_mem q]; simp
  · rw [Set.indicator_of_not_mem (fun h => p (m.mp h).1),Set.indicator_of_not_mem p]; simp

def box (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ioc (0:ℝ) 1

theorem box_measurable (n : ℕ) : MeasurableSet (box n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem box_append (y : Fin (a+b) → ℝ) : y ∈ box (a+b) ↔ left y ∈ box a ∧ right y ∈ box b := by
  simp only [box,Set.mem_pi,Set.mem_univ,true_implies]
  constructor
  · intro h; exact ⟨fun j => h _,fun j => h _⟩
  · rintro ⟨h,h'⟩ j
    exact Fin.addCases h h' j

theorem box_indicator (F : (Fin a → ℝ) → ℂ) (G : (Fin b → ℝ) → ℂ) (y : Fin (a+b) → ℝ) :
    tcGaussJoin ((box a).indicator F) ((box b).indicator G) y =
      (box (a+b)).indicator (fun y => F (left y) * G (right y)) y := by
  change (box a).indicator F (left y) * (box b).indicator G (right y) = _
  have m := box_append y
  by_cases p : left y ∈ box a
  · by_cases q : right y ∈ box b
    · rw [Set.indicator_of_mem (m.mpr ⟨p,q⟩),Set.indicator_of_mem p,Set.indicator_of_mem q]
    · rw [Set.indicator_of_not_mem (fun h => q (m.mp h).2),Set.indicator_of_not_mem q,mul_zero]
  · rw [Set.indicator_of_not_mem (fun h => p (m.mp h).1),Set.indicator_of_not_mem p,zero_mul]

theorem cube_integrable (F : (Fin N → ℝ) → ℂ) :
    Integrable F (cube N) ↔ Integrable ((box N).indicator F) := by
  rw [integrable_indicator_iff (box_measurable N),cube_restrict]; rfl

theorem cube_append {F : (Fin a → ℝ) → ℂ} {G : (Fin b → ℝ) → ℂ}
    (hF : Integrable F (cube a)) (hG : Integrable G (cube b)) :
    Integrable (fun y => F (left y) * G (right y)) (cube (a+b)) := by
  rw [cube_integrable] at hF hG ⊢
  exact (tcGaussJoin_integrable hF hG).congr (Eventually.of_forall fun y => box_indicator F G y)

theorem Sides.append (h : Sides s₁) (h' : Sides s₂) : Sides (Fin.append s₁ s₂) := by
  constructor
  · intro j b
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [Fin.append_left] using h.inside j b
    · simpa [Fin.append_right] using h'.inside j b
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [Fin.append_left] using h.mirror j
    · simpa [Fin.append_right] using h'.mirror j
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [Fin.append_left] using h.apart j
    · simpa [Fin.append_right] using h'.apart j

theorem Local.append {p : (Fin a → Bool) → Prop} {q : (Fin b → Bool) → Prop} {e₁ e₂ : ℝ}
    {F : ℕ → (Fin a → ℝ) → ℂ} {G : ℕ → (Fin b → ℝ) → ℂ}
    (h : Local s₁ v₁ R p e₁ F) (h' : Local s₂ v₂ R q e₂ G) :
    Local (Fin.append s₁ s₂) (Fin.append v₁ v₂) R (balance p q) (e₁*e₂)
      (fun i y => F i (left y) * G i (right y)) := by
  refine ⟨h.sides.append h'.sides,?_,?_,?_,?_,?_⟩
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [Fin.append_left] using h.speed j
    · simpa [Fin.append_right] using h'.speed j
  · obtain ⟨σ,s⟩ := h.some
    obtain ⟨τ,t⟩ := h'.some
    refine ⟨Fin.append σ τ,?_,?_⟩
    · convert s using 1; funext j; simp
    · convert t using 1; funext j; simp
  · filter_upwards [h.integrable,h'.integrable] with i x y
    exact cube_append x y
  · intro σ
    obtain ⟨D,hD,hd⟩ := h.dominate (σ ∘ Fin.castAdd b)
    obtain ⟨E,hE,he⟩ := h'.dominate (σ ∘ Fin.natAdd a)
    refine ⟨fun x => ‖tcGaussJoin (fun x => (D x:ℂ)) (fun x => (E x:ℂ)) x‖,
      (tcGaussJoin_integrable hD.ofReal hE.ofReal).norm,?_⟩
    filter_upwards [hd,he] with i x y z
    rw [piece_append]
    unfold tcGaussJoin
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real]
    exact mul_le_mul ((x _).trans (le_abs_self _)) ((y _).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  · intro σ
    obtain ⟨L,h1,h2,h3⟩ := h.limit (σ ∘ Fin.castAdd b)
    obtain ⟨M,k1,k2,k3⟩ := h'.limit (σ ∘ Fin.natAdd a)
    refine ⟨tcGaussJoin L M,fun x => ?_,fun s x => ?_,fun s => ?_⟩
    · simp only [piece_append]
      exact (h1 _).mul (k1 _)
    · unfold tcGaussJoin
      by_cases t : p (σ ∘ Fin.castAdd b)
      · rw [k2 (fun u => s ⟨t,u⟩),mul_zero]
      · rw [h2 t,zero_mul]
    · obtain ⟨κ,x,y⟩ := h3 s.1
      obtain ⟨μ,z,w⟩ := k3 s.2
      refine ⟨κ*μ,?_,?_⟩
      · have := mul_pos x z
        linarith [show e₁*e₂*(κ*μ) = e₁*κ*(e₂*μ) by ring]
      · rw [tcGaussJoin_integral,y,w]; push_cast; rfl

/-- No nodes at all. -/
theorem Local.nil {s : Fin 0 → Bool → ℝ} {v : Fin 0 → ℝ} (R : ℕ → ℝ) :
    Local s v R (fun _ => True) 1 (fun _ _ => 1) := by
  have vol : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) :=
    ⟨by rw [volume_pi,Measure.pi_univ]; simp⟩
  have pe (r σ) (x : Fin 0 → ℝ) : piece s v r σ (fun _ => (1:ℂ)) x = 1 := by
    unfold piece
    have m : spot s v r σ x ∈ cell s σ := fun j => j.elim0
    rw [Set.indicator_of_mem m]; simp
  refine ⟨⟨fun j => j.elim0,fun j => j.elim0,fun j => j.elim0⟩,fun j => j.elim0,
    ⟨fun j => j.elim0,trivial⟩,Eventually.of_forall fun _ => integrable_const _,fun σ => ?_,fun σ => ?_⟩
  · refine ⟨fun _ => 1,integrable_const _,Eventually.of_forall fun i x => ?_⟩
    rw [pe]; simp
  · refine ⟨fun _ => 1,fun x => ?_,fun h => absurd trivial h,fun _ => ⟨1,by norm_num,by simp⟩⟩
    simp only [pe]; exact tendsto_const_nhds

end SignLaws.Master
