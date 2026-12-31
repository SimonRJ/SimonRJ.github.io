import Hopkins.TCMany

/-!
# Laurent functions of several nodes and exact rules

A rule is a measure with nodes and a weight that integrates every Laurent monomial
correctly. All such rules give the same integral of a Laurent function. The nodes are
indexed by any finite number, including zero.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins MeasureTheory OPAC038 Finset

variable {d e : ℕ}

def lmon (w : Fin d → ℂˣ) (u : Fin d → ℤ) : ℂ := ∏ i, (w i : ℂ)^u i

theorem lmon_add (w : Fin d → ℂˣ) (u v : Fin d → ℤ) : lmon w (u+v) = lmon w u * lmon w v := by
  simp only [lmon,Pi.add_apply,zpow_add₀ (Units.ne_zero _),prod_mul_distrib]

/-- Functions of the nodes that are Laurent polynomials. -/
inductive Laur : ((Fin d → ℂˣ) → ℂ) → Prop where
  | const (c : ℂ) : Laur (fun _ => c)
  | mono (u : Fin d → ℤ) : Laur (fun w => lmon w u)
  | add {F G : (Fin d → ℂˣ) → ℂ} : Laur F → Laur G → Laur (fun w => F w + G w)
  | mul {F G : (Fin d → ℂˣ) → ℂ} : Laur F → Laur G → Laur (fun w => F w * G w)

namespace Laur
variable {F G : (Fin d → ℂˣ) → ℂ}

theorem sub (hf : Laur F) (hg : Laur G) : Laur (fun w => F w - G w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Laur.const (-1)).mul hg)

theorem pow (hf : Laur F) (n : ℕ) : Laur (fun w => F w ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (Fin d → ℂˣ) → ℂ}
    (h : ∀ i ∈ s, Laur (F i)) : Laur (fun w => ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [sum_insert hi]
    exact h.1.add (ih h.2)

theorem prod {ι : Type*} (s : Finset ι) {F : ι → (Fin d → ℂˣ) → ℂ}
    (h : ∀ i ∈ s, Laur (F i)) : Laur (fun w => ∏ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [prod_insert hi]
    exact h.1.mul (ih h.2)

theorem zpower (i : Fin d) (u : ℤ) : Laur (fun w : Fin d → ℂˣ => (w i : ℂ)^u) := by
  have he : (fun w : Fin d → ℂˣ => (w i:ℂ)^u) =
      fun w => lmon w (fun j => if j = i then u else 0) := by
    funext w
    rw [lmon,prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [he]
  exact .mono _

theorem node (i : Fin d) : Laur (fun w : Fin d → ℂˣ => (w i : ℂ)) := by
  simpa only [zpow_one] using zpower i 1

theorem inv (i : Fin d) : Laur (fun w : Fin d → ℂˣ => (w i : ℂ)⁻¹) := by
  simpa only [zpow_neg_one] using zpower i (-1)

theorem target (T : List ℕ) : Laur (fun w : Fin d → ℂˣ => targetProduct T w) :=
  prod _ fun i _ => zpower i _

theorem coord' (i : ℕ) : Laur (fun w : Fin d → ℂˣ => coord w i) := by
  unfold coord
  split
  · exact node _
  · exact .const _

theorem coordInv (i : ℕ) : Laur (fun w : Fin d → ℂˣ => (coord w i)⁻¹) := by
  unfold coord
  split
  · exact inv _
  · exact .const _

theorem weyl : Laur (fun w : Fin d → ℂˣ => weylProduct w) := by
  refine prod _ fun j _ => prod _ fun i _ => ?_
  simp only [div_eq_mul_inv]
  exact (Laur.const 1).sub ((coord' j).mul (coordInv i))

theorem trace (k : ℕ) : Laur (fun w : Fin d → ℂˣ => tracePower w k) :=
  sum _ fun i _ => (node i).pow k

theorem cross (z : Fin e → ℂˣ) : Laur (fun w : Fin d → ℂˣ => crossProduct z w) := by
  refine prod _ fun i _ => prod _ fun j _ => ?_
  simp only [div_eq_mul_inv]
  exact (Laur.const _).sub ((node i).mul (.const _))

/-- Any map of the nodes that permutes or merges them. -/
theorem compose (hf : Laur F) (p : Fin d → Fin e) :
    Laur (fun w : Fin e → ℂˣ => F (w ∘ p)) := by
  induction hf with
  | const c => exact .const c
  | mono u =>
    simp only [lmon,Function.comp_apply]
    exact prod _ fun i _ => zpower _ _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

end Laur

variable {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
    {μ : Measure Ω} {ν : Measure Υ} {W : Ω → Fin d → ℂˣ} {K : Ω → ℂ}
    {W' : Υ → Fin d → ℂˣ} {K' : Υ → ℂ}

private def Joint (μ : Measure Ω) (W : Ω → Fin d → ℂˣ) (K : Ω → ℂ)
    (ν : Measure Υ) (W' : Υ → Fin d → ℂˣ) (K' : Υ → ℂ) : Prop :=
  ∀ u : Fin d → ℤ,
    Integrable (fun t => K t * lmon (W t) u) μ ∧ Integrable (fun t => K' t * lmon (W' t) u) ν ∧
    (∫ t, K t * lmon (W t) u ∂μ) = ∫ t, K' t * lmon (W' t) u ∂ν

private theorem preserve {F : (Fin d → ℂˣ) → ℂ} (hf : Laur F) (hh : Joint μ W K ν W' K') :
    Joint μ W (fun t => K t * F (W t)) ν W' (fun t => K' t * F (W' t)) := by
  induction hf generalizing K K' with
  | const c =>
    intro u
    obtain ⟨h₁,h₂,he⟩ := hh u
    simp only [mul_right_comm _ c,integral_mul_const,he]
    exact ⟨h₁.mul_const c,h₂.mul_const c,trivial⟩
  | mono v =>
    intro u
    simp only [mul_assoc,← lmon_add]
    exact hh (v+u)
  | add hf hg ih₁ ih₂ =>
    intro u
    obtain ⟨h₁,h₂,he⟩ := ih₁ hh u
    obtain ⟨h₃,h₄,he'⟩ := ih₂ hh u
    simp only [mul_add,add_mul]
    exact ⟨h₁.add h₃,h₂.add h₄,(integral_add h₁ h₃).trans
      ((congrArg₂ (· + ·) he he').trans (integral_add h₂ h₄).symm)⟩
  | mul hf hg ih₁ ih₂ =>
    simp only [← mul_assoc]
    exact ih₂ (ih₁ hh)

/-- Exact rules agree on Laurent functions. -/
theorem rules_agree {F : (Fin d → ℂˣ) → ℂ} (hf : Laur F) (hw : CoreMoments μ W K)
    (hw' : CoreMoments ν W' K') :
    Integrable (fun t => K t * F (W t)) μ ∧ Integrable (fun t => K' t * F (W' t)) ν ∧
    (∫ t, K t * F (W t) ∂μ) = ∫ t, K' t * F (W' t) ∂ν := by
  have hh : Joint μ W K ν W' K' :=
    fun u => ⟨hw.integrable u,hw'.integrable u,(hw.integral u).trans (hw'.integral u).symm⟩
  simpa [lmon] using preserve hf hh 0

theorem rule_integrable {F : (Fin d → ℂˣ) → ℂ} (hf : Laur F) (hw : CoreMoments μ W K) :
    Integrable (fun t => K t * F (W t)) μ := (rules_agree hf hw hw).1

/-- Two rules on separate nodes give a rule on all nodes. -/
theorem join_rules [SFinite μ] [SFinite ν] {Z : Ω → Fin d → ℂˣ} {J : Ω → ℂ} {V : Υ → Fin e → ℂˣ} {L : Υ → ℂ}
    (hz : CoreMoments μ Z J) (hv : CoreMoments ν V L) :
    CoreMoments (μ.prod ν) (fun x => Fin.append (Z x.1) (V x.2)) (fun x => J x.1 * L x.2) := by
  have h (u : Fin (d+e) → ℤ) (x : Ω × Υ) :
      J x.1 * L x.2 * ∏ i, ((Fin.append (Z x.1) (V x.2) i : ℂˣ) : ℂ)^u i =
      (J x.1 * ∏ i, (Z x.1 i:ℂ)^(u (Fin.castAdd e i))) *
        (L x.2 * ∏ i, (V x.2 i:ℂ)^(u (Fin.natAdd d i))) := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    ring
  constructor
  · intro u
    simp only [h]
    exact (hz.integrable _).mul_prod (hv.integrable _)
  · intro u
    simp only [h]
    rw [integral_prod_mul (fun x => J x * ∏ i, (Z x i:ℂ)^(u (Fin.castAdd e i)))
      (fun y => L y * ∏ i, (V y i:ℂ)^(u (Fin.natAdd d i))),hz.integral,hv.integral]
    have : u = 0 ↔ (fun i : Fin d => u (Fin.castAdd e i)) = 0 ∧
        (fun i : Fin e => u (Fin.natAdd d i)) = 0 := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨a,b⟩
        funext i
        exact Fin.addCases (fun j => congrFun a j) (fun j => congrFun b j) i
    by_cases a : (fun i : Fin d => u (Fin.castAdd e i)) = 0 <;>
      by_cases b : (fun i : Fin e => u (Fin.natAdd d i)) = 0 <;> simp [this,a,b]

theorem laur_append_left {F : (Fin (d+e) → ℂˣ) → ℂ} (hf : Laur F) (v : Fin e → ℂˣ) :
    Laur (fun z : Fin d → ℂˣ => F (Fin.append z v)) := by
  induction hf with
  | const c => exact .const c
  | mono u =>
    simp only [lmon,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
    exact (Laur.prod _ fun i _ => Laur.zpower _ _).mul (.const _)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem laur_append_right {F : (Fin (d+e) → ℂˣ) → ℂ} (hf : Laur F) (z : Fin d → ℂˣ) :
    Laur (fun v : Fin e → ℂˣ => F (Fin.append z v)) := by
  induction hf with
  | const c => exact .const c
  | mono u =>
    simp only [lmon,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
    exact (Laur.const _).mul (Laur.prod _ fun i _ => Laur.zpower _ _)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

/-- The coefficient of a row as an integral over an exact rule. -/
theorem character_rule (row : List ℕ) (n : ℕ) (hn : 0 < n) (f : ℕ → ℕ) (hd : row.length = d)
    (h0 : 0 < d) (hw : CoreMoments μ W K) :
    (∫ x, K x * (targetProduct row (W x) * weylProduct (W x) * corePowers n f (W x)) ∂μ) =
      (Character.value n row f : ℂ) := by
  subst hd
  cases row with
  | nil => exact absurd h0 (lt_irrefl _)
  | cons a l =>
    have hm : MonomialMoments (r := (a::l).length-1) μ W K := ⟨hw.integrable,hw.integral⟩
    have := character_integral (a::l) n hn f hm
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [rowIntegrand,mul_assoc]
    rfl

end SignLaws.Master
