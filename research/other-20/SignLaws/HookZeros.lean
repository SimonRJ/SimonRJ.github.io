import SignLaws.HookCoeff
import SchurSign

/-!
# Rows with some zeros, but not only zeros

For real numbers `α < β - 1/2` with `1/2 ≤ β ≤ 1` and every large `N` there is
an `n` between `N` and `2N` and an irreducible representation of the symmetric
group on `n` letters whose trace vanishes on a share of the classes strictly
between `α` and `β`. The representation belongs to a hook `(n-i, 1ⁱ)`.

If there were no such hook, the middle hooks would vanish on almost all
classes. By the branching rule their neighbours would do the same, step by
step, until the trivial character is reached, which has no zeros.
-/
noncomputable section
open Equiv Finset Filter Topology OPAC038 OPAC038.Fermion OPAC038.FrobeniusPoly
open OPAC038.SignCharacter OPAC038.CycleWeights OPAC038.Limit OPAC038.Singletons OPAC038.SignRow
open scoped Classical
namespace SignLaws.Hook

variable {r n : ℕ}

/-- The number of cycle types on which the hook does not vanish. -/
def nz (r n i : ℕ) : ℕ := ((rows n).filter fun f => D r n i f ≠ 0).card

def odds (n : ℕ) : ℕ := ((rows n).filter fun f => signNeg n f = true).card

theorem card_rows (n : ℕ) : (rows n).card = p n := by
  rw [rows,List.toFinset_card_of_nodup (columns_nd n)]
  rfl

theorem add_inj (k : ℕ) : Function.Injective (CycleWeights.add k) := by
  intro f g eq
  funext i
  have := congrFun eq i
  by_cases h : i = k <;> simpa [CycleWeights.add,put,h] using this

/-- Branching. -/
theorem D_one {i : ℕ} (hi : i+1 ≤ r) {f : ProfileFn} (hf : OPAC038.Profile n f) :
    D r (n+1) (i+1) (CycleWeights.add 1 f) = D r n (i+1) f - D r n i f := by
  have h := D_add (n:=n+1) (k:=1) le_rfl (by omega) hi (f:=f) (by simpa using hf)
  simpa using h

theorem push {i : ℕ} (P : ProfileFn → Prop) [DecidablePred P]
    (h : ∀ f, OPAC038.Profile n f → P f → D r (n+1) i (CycleWeights.add 1 f) ≠ 0) :
    ((rows n).filter P).card ≤ nz r (n+1) i := by
  refine card_le_card_of_injOn (CycleWeights.add 1) (fun f hf => ?_) (add_inj 1).injOn
  obtain ⟨a,b⟩ := mem_filter.mp (mem_coe.mp hf)
  have a' := CycleWeights.mem.mp a
  exact mem_coe.mpr (mem_filter.mpr ⟨CycleWeights.mem.mpr
    (add_profile (n:=n+1) le_rfl (by omega) (by simpa using a')),h f a' b⟩)

theorem step {i : ℕ} (hi : i+1 ≤ r) : nz r n i ≤ nz r (n+1) (i+1) + nz r n (i+1) := by
  have sub : (rows n).filter (fun f => D r n i f ≠ 0) ⊆
      ((rows n).filter fun f => D r n (i+1) f - D r n i f ≠ 0) ∪
        (rows n).filter fun f => D r n (i+1) f ≠ 0 := by
    intro f hf
    obtain ⟨a,b⟩ := mem_filter.mp hf
    by_cases h : D r n (i+1) f = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨a,by rw [h,zero_sub]; exact neg_ne_zero.mpr b⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨a,h⟩)
  have q : ((rows n).filter fun f => D r n (i+1) f - D r n i f ≠ 0).card ≤ nz r (n+1) (i+1) :=
    push _ fun f hf h => by rwa [D_one hi hf]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right q _))

theorem parts_le {f : ProfileFn} (hf : OPAC038.Profile n f) : OPAC038.parts n f ≤ n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with h|h
    · subst h; exact le_rfl
    obtain ⟨k,g,k1,kn,hg,rfl⟩ := cases_add h hf
    rw [parts_add k1 kn hg]
    have := ih (n-k) (by omega) hg
    omega

/-- The middle hook vanishes at odd permutations. -/
theorem middle {i : ℕ} (hi : i ≤ r) (e : 2*i+1 = n) : nz r n i + odds n ≤ p n := by
  rw [← card_rows,nz,odds,← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · refine disjoint_filter.mpr fun f hf a b => a ?_
    have hf' := CycleWeights.mem.mp hf
    have h := D_flip hi hi (by omega) hf'
    have s : Even (OPAC038.parts n f) := by
      simp only [signNeg,decide_eq_true_eq] at b
      have := parts_le hf'
      rw [Nat.even_iff]; omega
    rw [s.neg_one_pow] at h
    omega

/-- One step below a middle hook. -/
theorem beside {i : ℕ} (hi : i+1 ≤ r) (e : 2*i+2 = n) :
    nz r n i ≤ nz r (n+1) (i+1) + odds n := by
  have sub : (rows n).filter (fun f => D r n i f ≠ 0) ⊆
      ((rows n).filter fun f => ¬ signNeg n f = true ∧ D r n i f ≠ 0) ∪
        (rows n).filter fun f => signNeg n f = true := by
    intro f hf
    obtain ⟨a,b⟩ := mem_filter.mp hf
    by_cases h : signNeg n f = true
    · exact mem_union_right _ (mem_filter.mpr ⟨a,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨a,h,b⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  refine push _ fun f hf h => ?_
  have g := D_flip (r:=r) (i:=i) (j:=i+1) (by omega) hi (by omega) hf
  have s : Even (OPAC038.parts n f) := by
    have b := h.1
    simp only [signNeg,decide_eq_true_eq] at b
    have := parts_le hf
    rw [Nat.even_iff]; omega
  rw [s.neg_one_pow] at g
  rw [D_one hi hf,g]
  have := h.2
  omega

theorem first (r n : ℕ) : nz r n 0 = p n := by
  rw [← card_rows,nz,filter_true_of_mem]
  intro f hf
  rw [D_first r (CycleWeights.mem.mp hf)]
  exact one_ne_zero

/-! ### Asymptotic facts -/

theorem odds_eq (n : ℕ) : odds n = Reduction.signCount n := by
  rw [odds,Reduction.signCount,← List.toFinset_card_of_nodup ((columns_nd n).filter _)]
  congr 1
  ext f
  simp [rows]

theorem odds_upper (n : ℕ) : 2 * odds n ≤ p n := by
  have := sign_count_columns n
  rw [odds_eq,Reduction.signCount]
  omega

theorem odds_lower {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, (1/2 - δ) * (p n:ℝ) ≤ odds n := by
  filter_upwards [noTwo_limit.eventually_lt_const (show (0:ℝ) < 2*δ by linarith)] with n h
  rw [Limit.total_eq,div_lt_iff₀ (positive_p n)] at h
  have c : 2 * odds n + Parity.q n = p n := by
    have := Parity.count_odd n
    unfold Parity.oddClass at this
    rw [signCount_eq,Limit.total_eq] at this
    rw [odds_eq]
    exact this
  have c' : (2:ℝ) * odds n + Parity.q n = p n := by exact_mod_cast c
  have d : (Parity.q n:ℝ) ≤ noTwo n := by exact_mod_cast distinct_le n
  linarith

theorem next_p {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, (p (n+1):ℝ) ≤ (1+δ) * p n := by
  have h1 : Tendsto (fun n : ℕ => (((fun _ => 1 : ℕ → ℕ) n : ℕ):ℝ)/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have h := partition_ratio h1
  rw [mul_zero,neg_zero,Real.exp_zero] at h
  have lt : 1/(1+δ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have g := (tendsto_add_atTop_nat 1).eventually (h.eventually_const_lt lt)
  filter_upwards [g] with n hn
  simp only [Nat.add_sub_cancel] at hn
  rw [div_lt_div_iff₀ (by linarith) (positive_p _)] at hn
  linarith

/-! ### The gap argument -/

/-- The share of cycle types on which the hook vanishes. -/
def share (r n i : ℕ) : ℝ := 1 - (nz r n i : ℝ) / p n

theorem window {α β : ℝ} (hαβ : α < β - 1/2) (h1 : 1/2 ≤ β) (h2 : β ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∃ n, N ≤ n ∧ n ≤ 2*N ∧ ∃ i < n,
      α < share (2*N) n i ∧ share (2*N) n i < β := by
  obtain ⟨δ,d0,d1⟩ : ∃ δ : ℝ, 0 < δ ∧ 2*δ < β - 1/2 - α :=
    ⟨(β-1/2-α)/4,by linarith,by linarith⟩
  obtain ⟨N₀,big⟩ := eventually_atTop.mp ((odds_lower d0).and (next_p d0))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop 1] with N hN hN1
  by_contra! none
  -- every hook has few zeros or many
  have gap : ∀ n i, N ≤ n → n ≤ 2*N → i < n →
      (nz (2*N) n i:ℝ) < (1-α) * p n → (nz (2*N) n i:ℝ) ≤ (1-β) * p n := by
    intro n i a b c h
    have pp := positive_p n
    have x := none n a b i c (by
      unfold share
      have := (div_lt_iff₀ pp).mpr h
      linarith)
    unfold share at x
    exact (div_le_iff₀ pp).mp (by linarith)
  have claim : ∀ t n i, N ≤ n → n+t ≤ 2*N → 2*i+t+1 = n →
      (nz (2*N) n i:ℝ) ≤ (1-β) * p n := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro n i a b c
      apply gap n i a (by omega) (by omega)
      have pp := positive_p n
      obtain ⟨o,q⟩ := big n (hN.trans a)
      have u : (2:ℝ) * odds n ≤ p n := by exact_mod_cast odds_upper n
      have b0 : 0 ≤ 1-β := by linarith
      have q' := mul_le_mul_of_nonneg_left q b0
      have dd : (1-β)*δ ≤ δ := by nlinarith
      have dp := mul_le_mul_of_nonneg_right dd pp.le
      have key := mul_lt_mul_of_pos_right d1 pp
      match t, ih, b, c with
      | 0, _, b, c =>
        have m : (nz (2*N) n i:ℝ) + odds n ≤ p n := by
          exact_mod_cast middle (r:=2*N) (by omega) (by omega : 2*i+1 = n)
        nlinarith
      | 1, ih, b, c =>
        have m : (nz (2*N) n i:ℝ) ≤ nz (2*N) (n+1) (i+1) + odds n := by
          exact_mod_cast beside (r:=2*N) (by omega) (by omega : 2*i+2 = n)
        have x := ih 0 (by omega) (n+1) (i+1) (by omega) (by omega) (by omega)
        nlinarith
      | t+2, ih, b, c =>
        have m : (nz (2*N) n i:ℝ) ≤ nz (2*N) (n+1) (i+1) + nz (2*N) n (i+1) := by
          exact_mod_cast step (r:=2*N) (n:=n) (i:=i) (by omega)
        have x := ih (t+1) (by omega) (n+1) (i+1) (by omega) (by omega) (by omega)
        have y := ih t (by omega) n (i+1) a (by omega) (by omega)
        have z := mul_le_mul_of_nonneg_right (show 1-β ≤ 1/2 by linarith) pp.le
        nlinarith
  have x := claim (N-1) N 0 le_rfl (by omega) (by omega)
  rw [first] at x
  have := mul_pos (show 0 < β by linarith) (positive_p N)
  linarith

/-! ### Representations -/

theorem stair_sum (r : ℕ) :
    2 * ∑ j : Fin (r+1), ((r-j.val : ℕ):ℤ) = ((r+1:ℕ):ℤ) * (((r+1:ℕ):ℤ)-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ,mul_add]
    have : (∑ i : Fin (r+1), ((r+1-(i.succ).val : ℕ):ℤ)) = ∑ j : Fin (r+1), ((r-j.val : ℕ):ℤ) :=
      sum_congr rfl fun i _ => by rw [Fin.val_succ]; congr 1; omega
    rw [this,ih]
    push_cast [Fin.val_zero]
    ring

theorem point_level {i : ℕ} (hi : i ≤ r) : level n (point r n i) := by
  unfold level point
  rw [sum_add_distrib,mul_add,stair_sum]
  have : (∑ j : Fin (r+1), if j.val = i then (n:ℤ) else 0) = n := by
    rw [sum_eq_single (⟨i,by omega⟩ : Fin (r+1))]
    · simp
    · intro b _ hb
      exact if_neg fun q => hb (Fin.ext q)
    · simp
  rw [this]
  ring

theorem point_nn (r n i : ℕ) : NN (point r n i) := by
  intro j
  unfold point
  split <;> positivity

theorem point_inj {i : ℕ} (hi : i < n) : Function.Injective (point r n i) := by
  intro a b h
  unfold point at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem signed_neg {F : Perm (Fin n) → ℤ} (h : Virtual.Signed F) :
    Virtual.Signed fun g => -1 * F g := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨b,a,hb,ha,fun g => by show -1 * F g = _; rw [e]; ring⟩

/-- Every hook coefficient is, up to a sign, the trace of an irreducible representation. -/
theorem realise {i : ℕ} (hi : i < n) (hr : i ≤ r) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V) (s : ℤ), s ≠ 0 ∧
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
      ∀ g, LinearMap.trace ℂ V (ρ g) = ((s * D r n i (profile g) : ℤ) : ℂ) := by
  have hn : 0 < n := by omega
  have virt : Virtual.Signed fun g : Perm (Fin n) => D r n i (profile g) := by
    have h := Virtual.alt_signed (r:=r)
      (fun g : Perm (Fin n) => cycleProduct r n (profile g)) (Virtual.power_action n hn)
      (Reflection.roots (r+1)) (point r n i)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp_rw [cycles_eq] at h
    exact h
  have unit : (∑ g : Perm (Fin n), D r n i (profile g) ^ 2) =
      (Fintype.card (Perm (Fin n)) : ℤ) := by
    apply norm_of_avg n (D r n i)
    have e := gram_exact n _ _ (point_level (n:=n) hr) (point_level (n:=n) hr)
    rw [K_self _ (point_nn r n i) (point_inj hi),Int.cast_one] at e
    exact e
  obtain ⟨s,hs,hv,h0⟩ : ∃ s : ℤ, s^2 = 1 ∧
      Virtual.Signed (fun g : Perm (Fin n) => s * D r n i (profile g)) ∧
      0 ≤ s * D r n i (profile (1 : Perm (Fin n))) := by
    rcases le_total 0 (D r n i (profile (1 : Perm (Fin n)))) with h|h
    · exact ⟨1,by norm_num,by simpa using virt,by simpa using h⟩
    · exact ⟨-1,by norm_num,signed_neg virt,by linarith⟩
  obtain ⟨V,ad,mo,fd,ρ,nt,si,tr⟩ := Schur.irreducible _ hv
    (by simp_rw [mul_pow,hs,one_mul]; exact unit) h0
  exact ⟨V,ad,mo,fd,ρ,s,by rintro rfl; norm_num at hs,Schur.simple_of_subspaces ρ nt si,tr⟩

theorem zero_classes (r n i : ℕ) :
    (Nat.card {C : Classes n // D r n i (profile (representative C)) = 0} : ℝ) /
      Nat.card (Classes n) = share r n i := by
  have he := count_classes n (fun f => decide (D r n i f = 0))
  simp only [decide_eq_true_eq] at he
  have c : ((rows n).filter fun f => D r n i f = 0).card + nz r n i = p n := by
    rw [← card_rows]
    exact filter_card_add_filter_neg_card_eq_card _
  have z : Nat.card {C : Classes n // D r n i (profile (representative C)) = 0} =
      ((rows n).filter fun f => D r n i f = 0).card := by
    rw [he,← List.toFinset_card_of_nodup ((columns_nd n).filter _)]
    congr 1
    ext f
    simp [rows]
  have c' : (((rows n).filter fun f => D r n i f = 0).card : ℝ) + nz r n i = p n := by
    exact_mod_cast c
  rw [z,Limit.total_eq,share,eq_sub_iff_add_eq,← add_div,c',div_self (positive_p n).ne']

/-- Between `N` and `2N` there is always an `n` such that some irreducible complex
representation of the symmetric group on `n` letters has only real traces, and the
trace zero on a share of the conjugacy classes strictly between `α` and `β`. -/
theorem some_zeros (α β : ℝ) (hαβ : α < β - 1/2) (h1 : 1/2 ≤ β) (h2 : β ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∃ n, N ≤ n ∧ n ≤ 2*N ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
          (ρ : Representation ℂ (Perm (Fin n)) V),
        IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
        (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
        α < (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
            LinearMap.trace ℂ V (ρ g) = 0} : ℝ) / Nat.card (ConjClasses (Perm (Fin n))) ∧
        (Nat.card {C : ConjClasses (Perm (Fin n)) // ∀ g, ConjClasses.mk g = C →
            LinearMap.trace ℂ V (ρ g) = 0} : ℝ) / Nat.card (ConjClasses (Perm (Fin n))) < β := by
  filter_upwards [window hαβ h1 h2] with N hN
  obtain ⟨n,a,b,i,hi,lo,up⟩ := hN
  obtain ⟨V,ad,mo,fd,ρ,s,hs,si,tr⟩ := realise (r:=2*N) hi (by omega)
  have eq : (fun C : Classes n => ∀ g, ConjClasses.mk g = C →
      LinearMap.trace ℂ V (ρ g) = 0) =
      (fun C => D (2*N) n i (profile (representative C)) = 0) := by
    funext C
    apply propext
    constructor
    · intro h
      have := h _ (mk_repr C)
      rw [tr,Int.cast_eq_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hs
    · intro h g hg
      subst hg
      rw [class_profile] at h
      rw [tr,h,mul_zero,Int.cast_zero]
  refine ⟨n,a,b,V,ad,mo,fd,ρ,si,fun g => by rw [tr,Complex.intCast_im],?_,?_⟩
  · rw [eq,zero_classes]; exact lo
  · rw [eq,zero_classes]; exact up

end SignLaws.Hook
