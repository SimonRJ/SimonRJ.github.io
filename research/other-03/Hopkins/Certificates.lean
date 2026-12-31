import Hopkins.Tests
import Hopkins.Rectangles

/-!
# Finite certificates from the sequential sign condition

Fix an upper bound B on all normalized multiplicities. At a point with
the sequential sign property, finitely many rational threshold tests
eventually suffice to force a negative sign on every bounded typical
column matching that point. The degree cutoff and the number of tests
are both controlled by the single parameter l.
-/
noncomputable section
namespace Hopkins
open Filter Topology OPAC038 OPAC038.Singletons

def questions (l : ℕ) : Finset Test :=
  (Finset.range l).image (Classical.choose (exists_surjective_nat Test))

theorem questions_exhaust (t : Test) : ∀ᶠ l in atTop, t ∈ questions l := by
  obtain ⟨i,hi⟩ := (Classical.choose_spec (exists_surjective_nat Test)) t
  exact (eventually_gt_atTop i).mono fun _ h =>
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,hi⟩

theorem coordinates_of_tests {g : ℕ → ℕ → ℝ} {y : ℕ → ℝ}
    (h : ∀ t : Test, ∀ᶠ i in atTop, Pass (g i) t ↔ Pass y t)
    (k : ℕ) (hk : 0 < k) : Tendsto (fun i => g i k) atTop (𝓝 (y k)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    filter_upwards [h (m,q)] with i hi
    exact hq.trans_le (hi.mpr hq'.le)
  · intro a ha
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    filter_upwards [h (m,q)] with i hi
    exact (lt_of_not_ge (fun he => not_le.mpr hq (hi.mp he))).trans hq'

def Certified (α B : ℝ) (row : ℕ → List ℕ) (typ : ℕ → (ℕ → ℕ) → Prop)
    (l : ℕ) (y : ℕ → ℝ) : Prop :=
  ∀ n ≥ l, ∀ f ∈ columns n, typ n f → (∀ k, normalized α n f k ≤ B) →
    (∀ t ∈ questions l, Pass (normalized α n f) t ↔ Pass y t) →
    Character.value n (row n) f < 0

theorem certified_tests (α B : ℝ) (row : ℕ → List ℕ) (typ : ℕ → (ℕ → ℕ) → Prop)
    (l : ℕ) (x y : ℕ → ℝ) (h : ∀ t ∈ questions l, Pass x t ↔ Pass y t)
    (hx : Certified α B row typ l x) : Certified α B row typ l y := by
  intro n hn f hf ht hb he
  exact hx n hn f hf ht hb (fun t ht => (he t ht).trans (h t ht).symm)

def rootScale (α : ℝ) (n : ℕ) : ℝ := Real.sqrt n / α

/-- Failure at arbitrarily large depths would give a countersequence. -/
theorem eventually_certified {α : ℝ} (B : ℝ) {x : ℕ → ℝ}
    {row : ℕ → List ℕ} {typ : ℕ → (ℕ → ℕ) → Prop}
    (h : SignInput (rootScale α) x row typ) :
    ∀ᶠ l in atTop, Certified α B row typ l (fun k => x k / k) := by
  by_contra hn
  have fail := frequently_atTop.mp (not_eventually.mp hn)
  have bad (i : ℕ) : ∃ l ≥ i, ∃ n ≥ l, ∃ f ∈ columns n, typ n f ∧
      (∀ k, normalized α n f k ≤ B) ∧
      (∀ t ∈ questions l, Pass (normalized α n f) t ↔ Pass (fun k => x k / k) t) ∧
      ¬ Character.value n (row n) f < 0 := by
    obtain ⟨l,hl,hl'⟩ := fail i
    unfold Certified at hl'
    push_neg at hl'
    obtain ⟨n,hn,f,hf,ht,hb,he,hv⟩ := hl'
    exact ⟨l,hl,n,hn,f,hf,ht,hb,he,not_lt.mpr hv⟩
  choose l hl n hn' f hf ht hb he hv using bad
  have ltend : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_id
  have ntend : Tendsto n atTop atTop := tendsto_atTop_mono hn' ltend
  obtain ⟨φ,hφ,hmono⟩ := strictMono_subseq_of_tendsto_atTop ntend
  have hlim : ProfileLimit (rootScale α) x (n ∘ φ) (f ∘ φ) := by
    refine ⟨?_,B,fun i k => hb (φ i) k⟩
    intro k hk
    apply coordinates_of_tests (g := fun i => normalized α (n (φ i)) (f (φ i)))
      (y := fun k => x k / k) _ k hk
    intro t
    filter_upwards [(ltend.comp hφ.tendsto_atTop).eventually (questions_exhaust t)] with i hi
    exact he (φ i) t hi
  obtain ⟨i, hi⟩ := (h _ hmono _ (fun i => hf (φ i)) (fun i => ht (φ i)) hlim).exists
  exact hv (φ i) hi

end Hopkins
