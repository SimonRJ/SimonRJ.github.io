import SignLaws.Edge
import SignLaws.Alternating
import SignLaws.HookCoeff

/-!
# Both parities, and the edge without zeros for the alternating groups

The rows made of blocks have the same limit on the even and on the odd
classes. Their restrictions to the alternating groups give irreducible
representations whose share of negative traces tends to any prescribed
`a < 1 - 1/e`, while the share of vanishing traces tends to zero.
-/
noncomputable section
open Equiv Equiv.Perm Filter Finset Topology OPAC038 OPAC038.Limit OPAC038.SignCharacter Real
open OPAC038.CycleWeights OPAC038.Singletons OPAC038.SignRow OPAC038.WindowLaw
open OPAC038.Character OPAC038.Reduction
open scoped Classical
namespace SignLaws

/-- The number of cycle types of even permutations with a given property. -/
def evenSet (n : ℕ) (Q : (ℕ → ℕ) → Prop) : Finset (ℕ → ℕ) :=
  (rows n).filter fun f => signNeg n f = false ∧ Q f

def evens (n : ℕ) (Q : (ℕ → ℕ) → Prop) : ℕ := (evenSet n Q).card

theorem mem_evens {n : ℕ} {Q : (ℕ → ℕ) → Prop} {f : ℕ → ℕ} :
    f ∈ evenSet n Q ↔ f ∈ rows n ∧ signNeg n f = false ∧ Q f := by
  unfold evenSet
  exact mem_filter

def bads (n : ℕ) (b : (ℕ → ℕ) → Bool) : ℕ := ((rows n).filter fun f => b f = true).card

theorem filter_rows (n : ℕ) (b : (ℕ → ℕ) → Bool) :
    ((columns n).filter b).length = ((rows n).filter fun f => b f = true).card := by
  rw [← List.toFinset_card_of_nodup ((columns_nd n).filter _)]
  congr 1
  ext f
  simp [rows]

theorem parity_add {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℕ} (hf : OPAC038.Profile (n-1) f) :
    signNeg n (CycleWeights.add 1 f) = signNeg (n-1) f := by
  unfold signNeg
  rw [Hook.parts_add le_rfl hn hf]
  congr 2
  omega

theorem add_inj (k : ℕ) : Function.Injective (CycleWeights.add k) := by
  intro f g eq
  funext i
  have := congrFun eq i
  by_cases h : i = k <;> simpa [CycleWeights.add,put,h] using this

theorem evens_step {n j : ℕ} (hn : 1 ≤ n) :
    evens n (fun f => j+1 ≤ f 1) = evens (n-1) (fun f => j ≤ f 1) := by
  unfold evens
  rw [← card_image_of_injective (evenSet (n-1) _) (add_inj 1)]
  congr 1
  ext f
  constructor
  · intro h
    obtain ⟨a,b,c⟩ := mem_evens.mp h
    have m : f ∈ (rows n).filter (fun g => 1 ≤ 1*g 1) := mem_filter.mpr ⟨a,by omega⟩
    rw [inserted le_rfl hn] at m
    obtain ⟨g,hg,rfl⟩ := mem_image.mp m
    rw [parity_add hn (CycleWeights.mem.mp hg)] at b
    refine mem_image_of_mem _ (mem_evens.mpr ⟨hg,b,?_⟩)
    simpa [CycleWeights.add,put] using c
  · intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    obtain ⟨a,b,c⟩ := mem_evens.mp hg
    have pg := CycleWeights.mem.mp a
    refine mem_evens.mpr ⟨CycleWeights.mem.mpr (Hook.add_profile le_rfl hn pg),?_,?_⟩
    · rwa [parity_add hn pg]
    · simpa [CycleWeights.add,put] using c

theorem evens_least (n j : ℕ) (h : j ≤ n) :
    evens n (fun f => j ≤ f 1) = evens (n-j) (fun f => 0 ≤ f 1) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [evens_step (by omega),ih (n-1) (by omega),Nat.sub_sub,Nat.add_comm 1 j]

theorem evens_mono {n : ℕ} {Q R : (ℕ → ℕ) → Prop} (h : ∀ f, Q f → R f) :
    evens n Q ≤ evens n R := by
  apply card_le_card
  intro f hf
  obtain ⟨a,b,c⟩ := mem_evens.mp hf
  exact mem_evens.mpr ⟨a,b,h f c⟩

theorem evens_split (n k : ℕ) :
    evens n (fun f => window k f = true) + evens n (fun f => k+1 ≤ f 1) =
      evens n (fun f => 1 ≤ f 1) := by
  unfold evens
  rw [← card_union_of_disjoint]
  · congr 1
    ext f
    simp only [mem_union,mem_evens,window,decide_eq_true_eq]
    constructor
    · rintro (⟨a,b,c⟩|⟨a,b,c⟩)
      · exact ⟨a,b,c.1⟩
      · exact ⟨a,b,by omega⟩
    · rintro ⟨a,b,c⟩
      by_cases h : f 1 ≤ k
      · exact .inl ⟨a,b,c,h⟩
      · exact .inr ⟨a,b,by omega⟩
  · refine disjoint_left.mpr fun f a b => ?_
    have := (mem_evens.mp a).2.2
    have h := (mem_evens.mp b).2.2
    simp only [window,decide_eq_true_eq] at this
    omega

theorem evens_all : Tendsto (fun n => (evens n (fun f => 0 ≤ f 1):ℝ)/p n) atTop (𝓝 (1/2)) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub sign_limit
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  apply h.congr'
  filter_upwards with n
  have c : evens n (fun f => 0 ≤ f 1) + signCount n = p n := by
    have s : signCount n = ((rows n).filter fun f => signNeg n f = true).card := filter_rows n _
    have t : p n = (rows n).card := by
      rw [rows,List.toFinset_card_of_nodup (columns_nd n)]; rfl
    rw [s,t,evens,evenSet]
    have := filter_card_add_filter_neg_card_eq_card (s:=rows n) (fun f => signNeg n f = false)
    simpa using this
  have c' : (evens n (fun f => 0 ≤ f 1):ℝ) + signCount n = p n := by exact_mod_cast c
  rw [odd_eq,total_eq,← div_self (positive_p n).ne',← sub_div]
  congr 1
  linarith

theorem evens_least_limit {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun n => (k n:ℝ)/√(n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (evens n (fun f => k n ≤ f 1):ℝ)/p n) atTop
      (𝓝 (1/2 * exp (-(alpha*x)))) := by
  obtain ⟨_,small,grow⟩ := shift_growth hk
  apply ((evens_all.comp grow).mul (partition_ratio hk)).congr'
  filter_upwards [small] with n hn
  show (evens (n-k n) (fun f => 0 ≤ f 1):ℝ)/p (n-k n) * (p (n-k n)/p n) = _
  rw [evens_least n (k n) hn.le,div_mul_div_cancel₀ (positive_p _).ne']

theorem evens_window {k : ℕ → ℕ} {x : ℝ}
    (hk : Tendsto (fun n => (k n:ℝ)/√(n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (evens n (fun f => window (k n) f = true):ℝ)/p n) atTop
      (𝓝 (predicted x / 2)) := by
  have a : Tendsto (fun n : ℕ => (((fun _ => 1 : ℕ → ℕ) n : ℕ):ℝ)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have b : Tendsto (fun n => (((fun n => k n+1) n:ℕ):ℝ)/√(n:ℝ)) atTop (𝓝 x) := by
    simpa only [Nat.cast_add,add_div,add_zero] using hk.add a
  have h := (evens_least_limit a).sub (evens_least_limit b)
  have e : 1/2 * exp (-(alpha*0)) - 1/2 * exp (-(alpha*x)) = predicted x / 2 := by
    rw [mul_zero,neg_zero,exp_zero,predicted]; ring
  rw [e] at h
  apply h.congr
  intro n
  have s : (evens n (fun f => window (k n) f = true):ℝ) + evens n (fun f => k n+1 ≤ f 1) =
      evens n (fun f => 1 ≤ f 1) := by exact_mod_cast evens_split n (k n)
  rw [← sub_div]
  congr 1
  show (evens n (fun f => 1 ≤ f 1):ℝ) - evens n (fun f => k n+1 ≤ f 1) = _
  linarith

theorem evens_union {n : ℕ} {Q R : (ℕ → ℕ) → Prop} {b : (ℕ → ℕ) → Bool}
    (h : ∀ f, OPAC038.Profile n f → Q f → b f = false → R f) :
    evens n Q ≤ bads n b + evens n R := by
  refine (card_le_card (t:=(rows n).filter (fun f => b f = true) ∪ evenSet n R) ?_).trans (card_union_le _ _)
  intro f hf
  obtain ⟨x,y,z⟩ := mem_evens.mp hf
  by_cases c : b f = true
  · exact mem_union_left _ (mem_filter.mpr ⟨x,c⟩)
  · exact mem_union_right _ (mem_evens.mpr ⟨x,y,h f (CycleWeights.mem.mp x) z (by simpa using c)⟩)

/-- The negative values of the rows made of blocks, on the even classes only. -/
theorem evens_negative {γ : ℝ} (hg : 0 < γ) (hu : γ < 1) {e : ℕ → List ℕ}
    (spec : SectionTwo γ e) :
    Tendsto (fun n => (evens n (fun f => value n (e n) f < 0):ℝ)/p n) atTop
      (𝓝 ((1-exp (-γ))/2)) := by
  obtain ⟨bad,δ,h⟩ :=
    ((comparison_every_ratio hg hu spec).asymptotic spec hg hu).estimate
  have hx : 0 < γ/alpha := div_pos hg alpha_pos
  have l : Tendsto (fun n => (square e n-δ n)/√(n:ℝ)) atTop (𝓝 (γ/alpha)) := by
    simpa only [sub_div,sub_zero] using h.rk.sub h.error
  have u : Tendsto (fun n => (square e n+δ n)/√(n:ℝ)) atTop (𝓝 (γ/alpha)) := by
    simpa only [add_div,add_zero] using h.rk.add h.error
  obtain ⟨hl,ltend,_⟩ := rounding (y:=fun n => square e n-δ n) hx l
  obtain ⟨hr,_,utend⟩ := rounding (y:=fun n => square e n+δ n) hx u
  have wl := evens_window ltend
  have wu := evens_window utend
  have b0 : Tendsto (fun n => (bads n (bad n):ℝ)/p n) atTop (𝓝 0) := by
    apply h.thin.congr
    intro n
    rw [badShare,pct,filter_rows]; rfl
  have pr : predicted (γ/alpha) / 2 = (1-exp (-γ))/2 := by
    rw [predicted,mul_div_cancel₀ _ alpha_pos.ne']
  rw [pr] at wl wu
  have lo := wl.sub b0
  have up := b0.add wu
  rw [sub_zero] at lo
  rw [zero_add] at up
  have both : ∀ᶠ n in atTop,
      evens n (fun f => window (lower (square e n-δ n)) f = true) ≤
        bads n (bad n) + evens n (fun f => value n (e n) f < 0) ∧
      evens n (fun f => value n (e n) f < 0) ≤
        bads n (bad n) + evens n (fun f => window (upper (square e n+δ n)) f = true) := by
    filter_upwards [hl,hr,h.last,h.coeff] with n lo hi last cert
    have gd : ∀ f, OPAC038.Profile n f → bad n f = false →
        good n (e n) (lower (square e n-δ n)) (upper (square e n+δ n)) f := by
      intro f hf clean
      obtain ⟨one,ha,b⟩ := cert f hf clean
      have pos : 0 < (A n (e n) f:ℝ) := by exact_mod_cast ha
      have x1 := mul_lt_mul_of_pos_right (lower_bounds lo).2 pos
      have x2 := mul_le_mul_of_nonneg_right (upper_bounds hi).1 pos.le
      obtain ⟨left,right⟩ := abs_le.mp b
      refine ⟨one,ha,?_,?_⟩
      · have g : (lower (square e n-δ n):ℝ) * A n (e n) f < B n (e n) f := by
          linarith only [left,x1]
        exact_mod_cast g
      · have g : (B n (e n) f:ℝ) ≤ (upper (square e n+δ n):ℝ) * A n (e n) f := by
          linarith only [right,x2]
        exact_mod_cast g
    constructor
    · refine evens_union fun f hf w c => ?_
      have := (signs n (e n) _ _ f last (gd f hf c)).1 w
      simpa [negative] using this
    · refine evens_union fun f hf w c => ?_
      exact (signs n (e n) _ _ f last (gd f hf c)).2 (by simpa [nonpos] using w.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [both] with n h
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (positive_p n).le
    rw [sub_le_iff_le_add']
    exact_mod_cast h.1
  · filter_upwards [both] with n h
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (positive_p n).le
    exact_mod_cast h.2

/-! ### Classes of the alternating group -/

variable {n : ℕ}

def evenShare (Q : Classes n → Prop) : ℕ := Nat.card {C : Classes n // ¬ Parity.oddClass C ∧ Q C}

theorem evens_classes (b : (ℕ → ℕ) → Prop) :
    evenShare (fun C : Classes n => b (profile (representative C))) = evens n b := by
  have he := count_classes n (fun f => !signNeg n f && decide (b f))
  rw [filter_rows] at he
  unfold evenShare evens evenSet
  have a : (fun C : Classes n => ¬ Parity.oddClass C ∧ b (profile (representative C))) =
      fun C => (!signNeg n (profile (representative C)) &&
        decide (b (profile (representative C)))) = true := by
    funext C
    apply propext
    unfold Parity.oddClass
    rw [← sign_negative]
    simp
  rw [a,he]
  congr 1
  ext f
  simp

theorem even_sign {C : Classes n} (h : ¬ Parity.oddClass C) : sign (representative C) = 1 := by
  rcases Int.units_eq_one_or (sign (representative C)) with s|s
  · exact s
  · exact absurd (by unfold Parity.oddClass; rw [s]; decide) h

theorem full_even (D : AltClasses n) : ¬ Parity.oddClass (full D) := by
  obtain ⟨a,rfl⟩ := ConjClasses.mk_surjective D
  have c : IsConj (representative (full (ConjClasses.mk a))) (a : Perm (Fin n)) :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (mk_repr _)
  unfold Parity.oddClass
  rw [isConj_iff_eq.mp (sign.map_isConj c),mem_alternatingGroup.mp a.2]
  decide

theorem alt_low (Q : Classes n → Prop) :
    evenShare Q ≤ Nat.card {D : AltClasses n // Q (full D)} := by
  have e : ∀ C : {C : Classes n // ¬ Parity.oddClass C ∧ Q C},
      full (ConjClasses.mk ⟨representative C.1,mem_alternatingGroup.mpr (even_sign C.2.1)⟩) =
        C.1 := fun C => by rw [full_mk,mk_repr]
  refine Nat.card_le_card_of_injective (fun C => ⟨ConjClasses.mk
    ⟨representative C.1,mem_alternatingGroup.mpr (even_sign C.2.1)⟩,by rw [e]; exact C.2.2⟩) ?_
  intro C D h
  have := congrArg full (Subtype.mk.inj h)
  rw [e,e] at this
  exact Subtype.ext this

/-- Two classes of the alternating group in the same class of the symmetric group agree
if there is a cycle of length two. -/
theorem full_inj {C D : AltClasses n} (h : full C = full D)
    (two : profile (representative (full D)) 2 ≠ 0) : C = D := by
  obtain ⟨b,rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨a,rfl⟩ := ConjClasses.mk_surjective D
  rw [full_mk,class_profile] at two
  obtain ⟨c,hc,com⟩ := odd_commuting two
  rcases two_classes hc h with k|k
  · exact k
  · rw [k]
    congr 1
    exact Subtype.ext com

theorem alt_high {τ : Perm (Fin n)} (hτ : sign τ = -1) (Q : Classes n → Prop) :
    Nat.card {D : AltClasses n // Q (full D)} ≤ evenShare Q + 2 * noTwo n := by
  letI := Fintype.ofFinite (AltClasses n)
  let T : AltClasses n → Prop := fun D => profile (representative (full D)) 2 = 0
  have s : Nat.card {D : AltClasses n // Q (full D)} ≤
      Nat.card {D : AltClasses n // ¬ T D ∧ Q (full D)} + Nat.card {D // T D} := by
    have m : Nat.card {D : AltClasses n // Q (full D)} ≤
        Nat.card {D : AltClasses n // (¬ T D ∧ Q (full D)) ∨ T D} :=
      Nat.card_le_card_of_injective (fun D => ⟨D.1,by
        by_cases t : T D.1
        · exact .inr t
        · exact .inl ⟨t,D.2⟩⟩) (fun C D h => Subtype.ext (Subtype.mk.inj h))
    refine m.trans ?_
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_or _ _
  refine s.trans (Nat.add_le_add ?_ (card_over hτ fun C => profile (representative C) 2 = 0))
  refine Nat.card_le_card_of_injective
    (fun D => ⟨full D.1,full_even D.1,D.2.2⟩) fun C D h => ?_
  exact Subtype.ext (full_inj (Subtype.mk.inj h) D.2.1)

theorem alt_ratio (Q : ∀ n, Classes n → Prop) {x : ℝ}
    (h : Tendsto (fun n => (evenShare (Q n):ℝ)/p n) atTop (𝓝 x)) :
    Tendsto (fun n => (Nat.card {D : AltClasses n // Q n (full D)} : ℝ)/p n) atTop (𝓝 x) := by
  have z := h.add (noTwo_limit.const_mul 2)
  rw [mul_zero,add_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h z ?_ ?_
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (by exact_mod_cast alt_low (Q n)) (positive_p n).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨τ,hτ⟩ := exists_odd hn
    rw [Limit.total_eq,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast alt_high hτ (Q n)) (positive_p n).le

theorem alt_all : Tendsto (fun n => (Nat.card (AltClasses n) : ℝ)/p n) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun n => (evenShare (fun _ : Classes n => True):ℝ)/p n) atTop (𝓝 (1/2)) := by
    apply evens_all.congr
    intro n
    have := evens_classes (n:=n) (fun f => 0 ≤ f 1)
    rw [← this]
    simp
  apply (alt_ratio (fun _ _ => True) h).congr
  intro n
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]

theorem alt_share (Q : ∀ n, Classes n → Prop) {x : ℝ}
    (h : Tendsto (fun n => (evenShare (Q n):ℝ)/p n) atTop (𝓝 (x/2))) :
    Tendsto (fun n => (Nat.card {D : AltClasses n // Q n (full D)} : ℝ)/Nat.card (AltClasses n))
      atTop (𝓝 x) := by
  have q := (alt_ratio Q h).div alt_all (by norm_num)
  rw [show x/2/(1/2) = x by ring] at q
  apply q.congr
  intro n
  exact div_div_div_cancel_right₀ (positive_p n).ne' _ _

/-- For every `a` with `0 < a < 1 - 1/e`, every `ε > 0` and every large `n` some
irreducible complex representation of the alternating group has only real traces,
a negative trace on a share of the classes that differs from `a` by less than
`ε`, and the trace zero on a share less than `ε`. -/
theorem alternating_edge (a : ℝ) (h0 : 0 < a) (h1 : a < 1 - exp (-1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : Module.Finite ℂ V) (ρ : Representation ℂ (alternatingGroup (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (alternatingGroup (Fin n))) ρ.asModule ∧
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
      |(Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          (LinearMap.trace ℂ V (ρ g)).re < 0} : ℝ) /
        Nat.card (ConjClasses (alternatingGroup (Fin n))) - a| < ε ∧
      (Nat.card {C : ConjClasses (alternatingGroup (Fin n)) // ∀ g, ConjClasses.mk g = C →
          LinearMap.trace ℂ V (ρ g) = 0} : ℝ) /
        Nat.card (ConjClasses (alternatingGroup (Fin n))) < ε := by
  have e1 := exp_pos (-1)
  have pa : 0 < 1-a := by linarith
  let γ := -log (1-a)
  have g0 : 0 < γ := neg_pos.mpr (log_neg pa (by linarith))
  have g1 : γ < 1 := by
    have : -1 < log (1-a) := (lt_log_iff_exp_lt pa).mpr (by linarith)
    show -log (1-a) < 1
    linarith
  have ga : 1 - exp (-γ) = a := by
    show 1 - exp (- -log (1-a)) = a
    rw [neg_neg,exp_log pa]; ring
  obtain ⟨e,spec,_⟩ := Contour.AllRatios.proposition_two γ g0 g1
  have hn : Tendsto (fun n => (evenShare (fun C : Classes n => classValue n (e n) C < 0):ℝ)/p n)
      atTop (𝓝 (a/2)) := by
    have := evens_negative g0 g1 spec
    rw [ga] at this
    apply this.congr
    intro n
    rw [← evens_classes (n:=n) (fun f => value n (e n) f < 0)]
    rfl
  have hv := zero_limit g0 g1 spec
  have hz : Tendsto (fun n => (evenShare (fun C : Classes n => classValue n (e n) C = 0):ℝ)/p n)
      atTop (𝓝 (0/2)) := by
    rw [zero_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun n => by positivity) fun n => ?_
    show _ ≤ (vanishing n (e n):ℝ)/Nat.card (Classes n)
    rw [Limit.total_eq]
    refine div_le_div_of_nonneg_right ?_ (positive_p n).le
    exact_mod_cast Nat.card_le_card_of_injective
      (fun C : {C : Classes n // ¬ Parity.oddClass C ∧ classValue n (e n) C = 0} =>
        (⟨C.1,C.2.2⟩ : {C : Classes n // classValue n (e n) C = 0}))
      (fun C D h => Subtype.ext (Subtype.mk.inj h))
  have ln := alt_share (fun n C => classValue n (e n) C < 0) hn
  have lz := alt_share (fun n C => classValue n (e n) C = 0) hz
  filter_upwards [lz.eventually_lt_const hε,(Metric.tendsto_nhds.mp ln) ε hε,spec,
    hv.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num),many_odd,eventually_ge_atTop 2]
    with n z d c v odd n2
  obtain ⟨V,ad,mo,fd,ρ,si,tr,_⟩ := Hopkins.trace_realisation (by omega) c.2.1
  have cl : ∀ (C : Classes n) (g : Perm (Fin n)), ConjClasses.mk g = C →
      LinearMap.trace ℂ V (ρ g) = (classValue n (e n) C : ℂ) := by
    intro C g hg
    rw [tr,classValue,← hg,class_profile]
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk 1⟩
  have pos : (0:ℝ) < Nat.card (Classes n) := by exact_mod_cast Nat.card_pos
  have ex : ∃ C : Classes n, Parity.oddClass C ∧ classValue n (e n) C ≠ 0 := by
    by_contra! k
    have le : (Nat.card {C : Classes n // Parity.oddClass C} : ℝ) ≤ vanishing n (e n) := by
      exact_mod_cast Nat.card_le_card_of_injective
        (fun C : {C : Classes n // Parity.oddClass C} =>
          (⟨C.1,k C.1 C.2⟩ : {C : Classes n // classValue n (e n) C = 0}))
        (fun C D h => Subtype.ext (Subtype.mk.inj h))
    rw [div_lt_iff₀ pos] at v
    linarith
  obtain ⟨C,oc,hC⟩ := ex
  have hs : sign (representative C) = -1 := by
    rcases Int.units_eq_one_or (sign (representative C)) with s|s
    · unfold Parity.oddClass at oc; rw [s] at oc; exact absurd oc (by decide)
    · exact s
  have ne : LinearMap.trace ℂ V (ρ (representative C)) ≠ 0 := by
    rw [cl C _ (mk_repr C)]
    exact_mod_cast hC
  have at' : ∀ (D : AltClasses n) (g : Alt n), ConjClasses.mk g = D →
      LinearMap.trace ℂ V (res (alternatingGroup (Fin n)) ρ g) =
        (classValue n (e n) (full D) : ℂ) := by
    intro D g hg
    rw [res_apply]
    exact cl _ _ (by rw [← hg,full_mk])
  refine ⟨V,ad,mo,fd,res (alternatingGroup (Fin n)) ρ,res_simple (ε:=sign) si hs ne,
    fun g => by rw [at' _ g rfl,Complex.intCast_im],?_,?_⟩
  · have eq : (fun D : AltClasses n => ∀ g, ConjClasses.mk g = D →
        (LinearMap.trace ℂ V (res (alternatingGroup (Fin n)) ρ g)).re < 0) =
        fun D => classValue n (e n) (full D) < 0 := by
      funext D
      apply propext
      constructor
      · intro h
        obtain ⟨g,hg⟩ := ConjClasses.mk_surjective D
        have := h g hg
        rw [at' D g hg,Complex.intCast_re] at this
        exact_mod_cast this
      · intro h g hg
        rw [at' D g hg,Complex.intCast_re]
        exact_mod_cast h
    rw [eq]
    rw [Real.dist_eq] at d
    exact d
  · have eq : (fun D : AltClasses n => ∀ g, ConjClasses.mk g = D →
        LinearMap.trace ℂ V (res (alternatingGroup (Fin n)) ρ g) = 0) =
        fun D => classValue n (e n) (full D) = 0 := by
      funext D
      apply propext
      constructor
      · intro h
        obtain ⟨g,hg⟩ := ConjClasses.mk_surjective D
        have := h g hg
        rw [at' D g hg] at this
        exact_mod_cast this
      · intro h g hg
        rw [at' D g hg]
        exact_mod_cast h
    rw [eq]
    exact z

end SignLaws
