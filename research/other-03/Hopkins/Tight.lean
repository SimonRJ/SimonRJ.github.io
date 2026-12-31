import Hopkins.Rectangles
import Hopkins.PartitionScale

/-!
# Uniform tightness of the largest multiplicity

A column containing at least h copies of some part i contributes to a
union bound with terms p(n - i h). Monotonicity charges h times each term
to the disjoint interval of h degrees immediately above n - i h.
The resulting bound holds at every degree.
-/

noncomputable section
namespace Hopkins
open Real OPAC038 OPAC038.Singletons OPAC038.Moment

private theorem cover_length {A : Type*} {a b c : A → Bool} {l : List A}
    (h : ∀ f ∈ l, a f = true → b f = true ∨ c f = true) :
    (l.filter a).length ≤ (l.filter b).length + (l.filter c).length := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have ht := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have hf := h f (List.mem_cons_self ..)
    cases ha : a f <;> cases hb : b f <;> cases hc : c f <;>
      simp [ha, hb, hc] at hf ⊢ <;> omega

private theorem cum_block (m h : ℕ) : cum m + h * p m ≤ cum (m + h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc, cum_step, Nat.add_comm (p _)]
    exact Nat.add_le_add ih (p_mono (by omega))

private def anyHigh (h K k : ℕ) (f : ℕ → ℕ) : Bool := by
  classical
  exact decide (∃ i, K < i ∧ i ≤ k ∧ h ≤ f i)

private theorem anyHigh_iff (h K k : ℕ) (f : ℕ → ℕ) :
    anyHigh h K k f = true ↔ ∃ i, K < i ∧ i ≤ k ∧ h ≤ f i := by
  simp only [anyHigh, decide_eq_true_eq]

private theorem charge_blocks (n h K k : ℕ) (hK : K ≤ k) (hh : 0 < h) (hk : k * h ≤ n) :
    cum (n - k * h) + h * ((columns n).filter (anyHigh h K k)).length ≤ cum (n - K*h) := by
  induction k, hK using Nat.le_induction with
  | base =>
    have he : (columns n).filter (anyHigh h K K) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro f _ hf
      obtain ⟨i, hi, h0, _⟩ := (anyHigh_iff _ _ _ _).mp hf
      omega
    simp [he]
  | succ k _ ih =>
    have hn : k+1 ≤ n := (Nat.le_mul_of_pos_right _ hh).trans hk
    let u : ℕ → ℕ := fun i => if i = k+1 then h else 0
    have hw : weight n u = (k+1)*h := by
      rw [weight_eq_sum_of_support (S := {k+1})]
      · simp [u]
      · simpa using hn
      · intro i hi
        simp [u, show i ≠ k+1 by simpa using hi]
    have he := survival_count n u (by simp [u])
      (fun i hi => by simp [u, show i ≠ k+1 by omega]) (hw.trans_le hk)
    rw [hw] at he
    have bound : ((columns n).filter (anyHigh h K (k+1))).length ≤
        ((columns n).filter (anyHigh h K k)).length + p (n - (k+1)*h) := by
      rw [← he]
      apply cover_length
      intro f _ hf
      obtain ⟨i, hi, hle, hf⟩ := (anyHigh_iff _ _ _ _).mp hf
      rcases Nat.eq_or_lt_of_le hle with rfl | hl
      · right
        apply (survives_iff _ _).mpr
        intro j
        by_cases hj : j = k+1
        · subst j
          simpa only [u, if_true] using hf
        · simp [u, hj]
      · exact Or.inl ((anyHigh_iff _ _ _ _).mpr ⟨i, hi, Nat.le_of_lt_succ hl, hf⟩)
    have g := cum_block (n - (k+1)*h) h
    have hkh : (k+1)*h = k*h+h := Nat.succ_mul _ _
    rw [show n - (k+1)*h + h = n - k*h by omega] at g
    have prev := ih (by omega)
    have e := Nat.mul_le_mul_left h bound
    rw [Nat.mul_add] at e
    omega

theorem multiplicity_tail_count (n h K : ℕ) (hh : 0 < h) (b : (ℕ → ℕ) → Bool)
    (hb : ∀ f ∈ columns n, b f = true → ∃ k, K < k ∧ h ≤ f k) :
    h * ((columns n).filter b).length ≤ cum (n - K*h) := by
  have hlen : ((columns n).filter b).length ≤
      ((columns n).filter (anyHigh h K (n / h))).length := by
    have aux : ((columns n).filter b).length ≤
        ((columns n).filter (anyHigh h K (n / h))).length +
        ((columns n).filter fun _ => false).length := by
      apply cover_length
      intro f hf hbf
      obtain ⟨k, hK, hk⟩ := hb f hf hbf
      obtain ⟨_, hs, hw⟩ := (mem_columns _ _).mp hf
      have hp : 0 < k := by omega
      have hn : k ≤ n := by
        by_contra! hn
        rw [hs k hn] at hk
        omega
      have kg : k * f k ≤ weight n f := total_ge n (fun i => i * f i) k hp hn
      exact Or.inl ((anyHigh_iff _ _ _ _).mpr
        ⟨k, hK, (Nat.le_div_iff_mul_le hh).mpr ((Nat.mul_le_mul_left k hk).trans
          (kg.trans_eq hw)), hk⟩)
    simpa using aux
  by_cases he : K ≤ n/h
  · have hblock := charge_blocks n h K (n/h) he hh (Nat.div_mul_le_self n h)
    exact (Nat.mul_le_mul_left h hlen).trans ((Nat.le_add_left _ _).trans hblock)
  · have hz : (columns n).filter (anyHigh h K (n/h)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro f _ hf
      obtain ⟨k, hK, hk, _⟩ := (anyHigh_iff _ _ _ _).mp hf
      omega
    rw [hz, List.length_nil] at hlen
    simp [Nat.eq_zero_of_le_zero hlen]

/-- A union bound for any event requiring a multiplicity at least h.
It is valid even when h exceeds the degree. -/
theorem multiplicity_count_bound (n h : ℕ) (hh : 0 < h) (b : (ℕ → ℕ) → Bool)
    (hb : ∀ f ∈ columns n, b f = true → ∃ k, h ≤ f k) :
    h * ((columns n).filter b).length ≤ cum n := by
  simpa using multiplicity_tail_count n h 0 hh b (by
    intro f hf hbf
    obtain ⟨k, hk⟩ := hb f hf hbf
    refine ⟨k, ?_, hk⟩
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, ((mem_columns _ _).mp hf).1] at hk
    omega)

/-- The elementary first-moment bound at the square-root scale. -/
theorem cumulative_sqrt_bound {n : ℕ} (hn : 0 < n) :
    (cum n : ℝ) ≤ 4 * √n * p n := by
  let k : ℕ := ⌈√(n : ℝ)⌉₊
  have hlo : √(n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hhi : (k : ℝ) < √n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have kp : 0 < (k : ℝ) := by linarith
  have hc : (k : ℝ) * cum n ≤ ((k : ℝ) * (k + 1) + n) * p n := by
    exact_mod_cast Limit.cumulative_exact n k
  apply le_of_mul_le_mul_left _ kp
  rw [← mul_assoc (k : ℝ)]
  apply hc.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl : (n : ℝ) ≤ (k : ℝ) * √n := by
    simpa [Real.mul_self_sqrt] using mul_le_mul_of_nonneg_right hlo (Real.sqrt_nonneg (n : ℝ))
  nlinarith only [hl, mul_le_mul_of_nonneg_left (show (k:ℝ)+1 ≤ 3*√n by linarith) kp.le]

/-- A finite-degree tail estimate for the largest normalized multiplicity.
The loose constant is independent of the degree and of all coordinates. -/
theorem multiplicity_bound {α B : ℝ} (ha : 0 < α) (hB : 0 < B) (n : ℕ) :
    columnMass n (fun f => ∃ k, B < normalized α n f k) ≤ 4 * α / B := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [columnMass, normalized, not_lt_of_ge hB.le]
    positivity
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  let h : ℕ := ⌈B * (√(n : ℝ) / α)⌉₊
  let b : (ℕ → ℕ) → Bool := fun f => decide (∃ k, B < normalized α n f k)
  have hh : 0 < h := Nat.ceil_pos.mpr (by positivity)
  have hb (f : ℕ → ℕ) (_ : f ∈ columns n) (hf : b f = true) : ∃ k, h ≤ f k := by
    obtain ⟨k,hk⟩ := of_decide_eq_true hf
    exact ⟨k, Nat.ceil_le.mpr ((lt_div_iff₀ (by positivity : 0 < √(n : ℝ) / α)).mp hk).le⟩
  let c : ℕ := ((columns n).filter b).length
  have hc : (h : ℝ) * c ≤ (cum n : ℝ) := by
    exact_mod_cast multiplicity_count_bound n h hh b hb
  have h1 : B * (√(n : ℝ) / α) * c ≤ 4 * √n * p n :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg c)).trans
      (hc.trans (cumulative_sqrt_bound hn'))
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ ha] at h1
  change (c : ℝ) / p n ≤ 4 * α / B
  rw [div_le_div_iff₀ (Limit.positive_p n) hB]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √(n : ℝ))
  linarith only [h1]

/-- Uniform tightness for the whole profile, with no limiting assumption. -/
theorem multiplicity_tight {α ε : ℝ} (ha : 0 < α) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, columnMass n (fun f => ∃ k, B < normalized α n f k) ≤ ε := by
  have hp : 0 < 4 * α / ε := by positivity
  refine ⟨4 * α / ε, hp, fun n => (multiplicity_bound ha hp n).trans ?_⟩
  rw [div_le_iff₀ hp, mul_div_cancel₀ _ hε.ne']

end Hopkins

