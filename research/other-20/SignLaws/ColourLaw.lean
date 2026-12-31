import SignLaws.ColourRare
import Hopkins.SmallTail
import Hopkins.TestLaw
import Hopkins.Model

/-!
# The joint law of the multiplicities of several colours

Among the tuples of a given total size, the normalised multiplicities of all colours converge
jointly to independent exponential variables. The limit of every event that depends on
finitely many threshold tests follows.
-/
noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons SignLaws.Growth Hopkins

/-! ## Finite combinations of tests -/

/-- Convergence on all finite conjunctions of tests gives convergence for every property that
depends on finitely many tests. -/
theorem bool_limit {T : Type} (N : ℕ → ((T → Prop) → Prop) → ℝ) (M : ((T → Prop) → Prop) → ℝ)
    (hN : ∀ n Q t, N n (fun x => Q x ∧ ¬ x t) + N n (fun x => Q x ∧ x t) = N n Q)
    (hM : ∀ Q t, M (fun x => Q x ∧ ¬ x t) + M (fun x => Q x ∧ x t) = M Q)
    (h0 : ∀ n, N n (fun _ => False) = 0) (m0 : M (fun _ => False) = 0)
    (hall : ∀ s : Finset T, Tendsto (fun n => N n (fun x => ∀ t ∈ s, x t)) atTop
      (𝓝 (M (fun x => ∀ t ∈ s, x t))))
    (s : Finset T) (P : (T → Prop) → Prop)
    (hP : ∀ x y, (∀ t ∈ s, x t ↔ y t) → P x → P y) :
    Tendsto (fun n => N n P) atTop (𝓝 (M P)) := by
  classical
  let E (r : Finset T) (Q : (T → Prop) → Prop) (x : T → Prop) := Q x ∧ ∀ u ∈ r, x u
  suffices main : ∀ r : Finset T, Tendsto (fun n => N n (E r P)) atTop (𝓝 (M (E r P))) by
    simpa [E] using main ∅
  induction s using Finset.induction_on generalizing P with
  | empty =>
    intro r
    by_cases h : ∃ x, P x
    · obtain ⟨x,hx⟩ := h
      have he : E r P = (fun y => ∀ t ∈ r, y t) := by
        funext y
        exact propext ⟨And.right,fun hy => ⟨hP x y (by simp) hx,hy⟩⟩
      rw [he]; exact hall r
    · have he : E r P = (fun _ => False) := by
        funext y
        exact propext ⟨fun hy => h ⟨y,hy.1⟩,False.elim⟩
      rw [he]; simp [h0,m0]
  | @insert t s _ ih =>
    intro r
    let W (b : Prop) (x : T → Prop) := P (Function.update x t b)
    have hW (b : Prop) (x y : T → Prop) (h : ∀ u ∈ s, x u ↔ y u) : W b x → W b y := by
      refine hP _ _ fun u hu => ?_
      by_cases e : u = t
      · subst e; simp
      · rw [Function.update_of_ne e,Function.update_of_ne e]
        exact h u ((Finset.mem_insert.mp hu).resolve_left e)
    have hE (b : Prop) (x : T → Prop) (h : x t ↔ b) : E r P x ↔ E r (W b) x := by
      have : Function.update x t b = x := by
        rw [← propext h]; exact Function.update_eq_self t x
      unfold E W; rw [this]
    have e1 : (fun x => E r P x ∧ ¬ x t) = (fun x => E r (W False) x ∧ ¬ x t) := by
      funext x
      exact propext (and_congr_left fun h => hE False x (iff_false_intro h))
    have e2 : (fun x => E r P x ∧ x t) = (fun x => E r (W True) x ∧ x t) := by
      funext x
      exact propext (and_congr_left fun h => hE True x (iff_true_intro h))
    have e3 (Q : (T → Prop) → Prop) : (fun x => E r Q x ∧ x t) = E (insert t r) Q := by
      funext x
      simp only [E,Finset.forall_mem_insert,and_assoc,and_left_comm,and_comm]
    have key (F : ((T → Prop) → Prop) → ℝ)
        (hF : ∀ Q t, F (fun x => Q x ∧ ¬ x t) + F (fun x => Q x ∧ x t) = F Q) :
        F (E r P) = F (E r (W False)) - F (E (insert t r) (W False)) +
          F (E (insert t r) (W True)) := by
      rw [← hF (E r P) t,e1,e2,e3 (W True),← hF (E r (W False)) t,e3 (W False)]; ring
    rw [key M hM]
    simp_rw [fun n => key (N n) (hN n)]
    exact ((ih _ (hW False) r).sub (ih _ (hW False) _)).add (ih _ (hW True) _)

/-! ## The exact count for lower bounds on the multiplicities -/

variable {c n m w : ℕ}

theorem weight_plus (N : ℕ) (s e : ℕ → ℕ) :
    weight N (fun j => s j + e j) = weight N s + weight N e := by
  unfold weight
  rw [← total_add]
  congr 1; funext j; ring

theorem profile_add {e : ℕ → ℕ} (he : Profile w e) (s : ℕ → ℕ) :
    Profile (m+w) (fun j => s j + e j) ↔ Profile m s := by
  have we : weight (m+w) e = w :=
    profile_ext (weight_self (m+w) e he.1 fun j hj => he.2.1 j (by omega)) he
  constructor
  · intro h
    have z : s 0 = 0 := by have := h.1; beta_reduce at this; omega
    have v (j : ℕ) (hj : m+w < j) : s j = 0 := by
      have := h.2.1 j hj; beta_reduce at this; omega
    have q := weight_self (m+w) s z v
    have u := h.2.2
    rw [weight_plus,we] at u
    rwa [show weight (m+w) s = m by omega] at q
  · intro h
    refine ⟨by beta_reduce; rw [h.1,he.1],fun j hj => by
      beta_reduce; rw [h.2.1 j (by omega),he.2.1 j (by omega)],?_⟩
    rw [weight_plus,we]
    have := profile_ext (weight_self (m+w) s h.1 fun j hj => h.2.1 j (by omega)) h
    rw [this]

/-- The tuples whose multiplicities dominate a given tuple. -/
theorem dominate_card (H : Fin c → (ℕ → ℕ)) (hH : Profile w (fun j => ∑ x, H x j)) :
    num c (m+w) (fun F => ∀ x j, H x j ≤ F x j) = coloured c m := by
  classical
  rw [num_eq,← tuples_card]
  have mem (F : Fin c → (ℕ → ℕ)) : (fun x j => F x j + H x j) ∈ tuples c (m+w) ↔ F ∈ tuples c m := by
    rw [mem_tuples,mem_tuples,← profile_add (m:=m) hH (fun j => ∑ x, F x j)]
    simp only [sum_add_distrib]
  have e : (tuples c (m+w)).filter (fun F => ∀ x j, H x j ≤ F x j) =
      (tuples c m).image (fun F x j => F x j + H x j) := by
    ext F
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨h,l⟩
      have g : (fun x j => (F x j - H x j) + H x j) = F := by
        funext x j; have := l x j; omega
      exact ⟨fun x j => F x j - H x j,(mem _).mp (by rw [g]; exact h),g⟩
    · rintro ⟨G,h,rfl⟩
      exact ⟨(mem G).mpr h,fun x j => Nat.le_add_left _ _⟩
  rw [e]
  refine card_image_of_injective _ fun F G h => ?_
  funext x j
  have := congrFun (congrFun h x) j
  beta_reduce at this
  omega

/-- The positions of the multiplicities: a colour and a part size, counted from zero. -/
abbrev Pos (c : ℕ) := Fin c × ℕ

def slot (h : Pos c → ℕ) (d : Pos c) (j : ℕ) : ℕ := if j = d.2+1 then h d else 0

theorem slot_sum (S : Finset (Pos c)) (h : Pos c → ℕ) (j : ℕ) :
    (∑ x, if j = 0 then 0 else if (x,j-1) ∈ S then h (x,j-1) else 0) = ∑ d ∈ S, slot h d j := by
  rcases j with _ | j
  · simp [slot]
  simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,slot,Nat.add_right_cancel_iff]
  rw [← sum_filter,← sum_filter]
  refine sum_nbij' (fun x => (x,j)) (fun d => d.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simpa using hx
  · rintro ⟨x,k⟩ hd
    obtain ⟨a,b⟩ := mem_filter.mp hd
    simp only at b; subst b; simpa using a
  · intro x _; rfl
  · rintro ⟨x,k⟩ hd
    have := (mem_filter.mp hd).2
    simp only at this; subst this; rfl
  · intro x _; rfl

theorem weight_none (N : ℕ) : weight N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change weight N (fun _ => 0) + (N+1)*0 = 0
    omega

theorem slot_profile (h : Pos c → ℕ) (d : Pos c) : Profile ((d.2+1)*h d) (slot h d) := by
  let N := (d.2+1)*h d+d.2+1
  have w := weight_self N (slot h d) (by simp [slot])
    (fun j hj => if_neg (by omega))
  have b := weight_bump (k:=d.2+1) (N:=N) (by omega) (by omega) (h d) (fun _ => 0)
  have g : bump (d.2+1) (h d) (fun _ => 0) = slot h d := by funext j; simp [bump,slot]
  rw [weight_none N,g,zero_add] at b
  rwa [b] at w

/-- The total size of prescribed lower bounds. -/
theorem lower_profile (S : Finset (Pos c)) (h : Pos c → ℕ) :
    Profile (∑ d ∈ S, (d.2+1)*h d) (fun j => ∑ d ∈ S, slot h d j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp,fun _ _ => by simp,by simpa using weight_none 0⟩
  | @insert d S hd ih =>
    have := (profile_add (m:=∑ d ∈ S, (d.2+1)*h d) (slot_profile h d)
      (fun j => ∑ d ∈ S, slot h d j)).mpr ih
    simp only [sum_insert hd]
    rw [add_comm]
    simpa only [add_comm] using this

theorem lower_card (S : Finset (Pos c)) (h : Pos c → ℕ) (hw : ∑ d ∈ S, (d.2+1)*h d ≤ n) :
    num c n (fun F => ∀ d ∈ S, h d ≤ F d.1 (d.2+1)) = coloured c (n-∑ d ∈ S, (d.2+1)*h d) := by
  classical
  have p := lower_profile S h
  simp_rw [← slot_sum] at p
  have := dominate_card (m:=n-∑ d ∈ S, (d.2+1)*h d) _ p
  rw [Nat.sub_add_cancel hw] at this
  rw [← this]
  unfold num
  congr 2
  funext F
  apply propext
  constructor
  · intro a x j
    rcases j with _ | j
    · simp
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    split_ifs with q
    · exact a (x,j) q
    · exact Nat.zero_le _
  · intro a d hd
    have := a d.1 (d.2+1)
    simpa [hd] using this

/-! ## The limit law -/

section Limits
variable [Palette]

/-- The limit of the normalised multiplicity of one colour at one part size. -/
def limitAt (ω : ℕ → ℝ) (d : Pos pal) : ℝ := baseX ω (pal*(d.2+1)+d.1.val)/(pal*((d.2:ℝ)+1))

/-- The normalised multiplicity of one colour at one part size. -/
def scaled (n : ℕ) (F : Fin pal → (ℕ → ℕ)) (d : Pos pal) : ℝ :=
  (F d.1 (d.2+1):ℝ)/stretch Limit.alpha n

theorem scaled_nonneg (n : ℕ) (F : Fin pal → (ℕ → ℕ)) (d : Pos pal) : 0 ≤ scaled n F d :=
  div_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.sqrt_nonneg _) Limit.alpha_pos.le)

theorem limitAt_nonneg (ω : ℕ → ℝ) (d : Pos pal) : 0 ≤ limitAt ω d :=
  div_nonneg (expQuantile_nonneg _) (by have := pal_real; positivity)

theorem limitAt_measurable (d : Pos pal) : Measurable (fun ω => limitAt ω d) :=
  (measurable_baseX _).div_const _

/-- The joint law of the limits. -/
theorem limit_law (S : Finset (Pos pal)) (a : Pos pal → ℝ) (ha : ∀ d ∈ S, 0 ≤ a d) :
    model.real {ω | ∀ d ∈ S, a d ≤ limitAt ω d} =
      exp (-∑ d ∈ S, pal*((d.2:ℝ)+1)*a d) := by
  classical
  have pr := pal_real
  let e (d : Pos pal) : ℕ := pal*(d.2+1)+d.1.val
  have mod (d : Pos pal) : e d % pal = d.1.val := by
    simp [e,Nat.mul_add_mod,Nat.mod_eq_of_lt d.1.isLt]
  have dv (d : Pos pal) : e d / pal = d.2+1 := by
    simp [e,Nat.mul_add_div pal_pos,Nat.div_eq_of_lt d.1.isLt]
  have inj : Function.Injective e := by
    rintro ⟨x,k⟩ ⟨y,l⟩ h
    have h1 := (mod (x,k)).symm.trans ((congrArg (· % pal) h).trans (mod (y,l)))
    have h2 := (dv (x,k)).symm.trans ((congrArg (· / pal) h).trans (dv (y,l)))
    simp only at h1 h2
    exact Prod.ext (Fin.ext h1) (by simpa using h2)
  let g (j : ℕ) : ℝ := pal*((j/pal:ℕ):ℝ)*a (⟨j%pal,Nat.mod_lt _ pal_pos⟩,j/pal-1)/j
  have ge (d : Pos pal) : (e d:ℝ)*g (e d) = pal*((d.2:ℝ)+1)*a d := by
    have p : (0:ℝ) < (e d:ℝ) := by
      have : 0 < e d := by unfold e; have := pal_pos; positivity
      exact_mod_cast this
    unfold g
    rw [mul_div_cancel₀ _ p.ne']
    have : ((⟨e d%pal,Nat.mod_lt _ pal_pos⟩,e d/pal-1) : Pos pal) = d :=
      Prod.ext (Fin.ext (mod d)) (by rw [dv]; rfl)
    rw [this,dv]; push_cast; ring
  have ep (d : Pos pal) : (0:ℝ) < (e d:ℝ) := by
    have : 0 < e d := by unfold e; have := pal_pos; positivity
    exact_mod_cast this
  have L := model_law.2.2 (S.image e) (fun k hk => by
      obtain ⟨d,_,rfl⟩ := mem_image.mp hk
      exact_mod_cast ep d) g (fun k hk => by
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
      have := ge d
      have q : 0 ≤ pal*((d.2:ℝ)+1)*a d := mul_nonneg (by positivity) (ha d hd)
      rw [← this] at q
      exact nonneg_of_mul_nonneg_right q (ep d))
  rw [sum_image (fun _ _ _ _ h => inj h)] at L
  simp_rw [ge] at L
  rw [← L]
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq,forall_mem_image]
  refine forall_congr' fun d => forall_congr' fun hd => ?_
  have p : (0:ℝ) < pal*((d.2:ℝ)+1) := by positivity
  rw [le_div_iff₀ (ep d),limitAt,le_div_iff₀ p,mul_comm (g _),ge,mul_comm (a d)]

/-- The joint lower tails of the multiplicities converge. -/
theorem count_limit (S : Finset (Pos pal)) (a : Pos pal → ℝ) (ha : ∀ d ∈ S, 0 ≤ a d) :
    Tendsto (fun n => (num pal n (fun F => ∀ d ∈ S, a d ≤ scaled n F d):ℝ)/coloured pal n)
      atTop (𝓝 (model.real {ω | ∀ d ∈ S, a d ≤ limitAt ω d})) := by
  rw [limit_law S a ha]
  have pr := pal_real
  have ap := Limit.alpha_pos
  have spos : 0 < √(pal:ℝ) := Real.sqrt_pos.mpr pr
  let α' := Limit.alpha/√(pal:ℝ)
  have ap' : 0 < α' := by positivity
  have st (n : ℕ) : stretch Limit.alpha n = √(n:ℝ)/α' := by
    unfold stretch α'
    push_cast
    rw [Real.sqrt_mul pr.le]
    field_simp; ring
  let shift (n : ℕ) := ∑ d ∈ S, (d.2+1)*⌈a d*(√(n:ℝ)/α')⌉₊
  have ht : Tendsto (fun n => (shift n:ℝ)/√n) atTop
      (𝓝 ((∑ d ∈ S, ((d.2:ℝ)+1)*a d)/α')) := by
    simp only [shift,Nat.cast_sum,Nat.cast_mul,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
    apply tendsto_finset_sum
    intro d hd
    simpa only [div_eq_mul_inv,Nat.cast_add,Nat.cast_one] using
      (scaled_ceil_limit ap' (ha d hd)).const_mul ((d.2:ℝ)+1)
  have hl := (coloured_law pal_pos).ratio ht
  have ex : √(pal:ℝ)*Limit.alpha*((∑ d ∈ S, ((d.2:ℝ)+1)*a d)/α') =
      ∑ d ∈ S, pal*((d.2:ℝ)+1)*a d := by
    have : √(pal:ℝ)*Limit.alpha/α' = pal := by
      unfold α'
      rw [div_div_eq_mul_div,mul_right_comm,Real.mul_self_sqrt pr.le,mul_div_assoc,
        div_self ap.ne',mul_one]
    rw [mul_div_left_comm,this,mul_comm,mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [ex] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0,(Limit.shift_growth ht).2.1] with n hn hw
  have q : 0 < √(n:ℝ)/α' := by positivity
  rw [← lower_card S (fun d => ⌈a d*(√(n:ℝ)/α')⌉₊) hw.le]
  congr 3
  funext F
  refine propext (forall_congr' fun d => forall_congr' fun _ => ?_)
  rw [Nat.ceil_le,scaled,st,le_div_iff₀ q]

end Limits
end SignLaws.Colours
