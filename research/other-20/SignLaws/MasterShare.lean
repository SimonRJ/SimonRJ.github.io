import SignLaws.MasterFormula
import SignLaws.ColourCount

/-!
# Almost all partitions are admissible

The master formula is stated for admissible columns. Here is the proof that a random
partition with `c` colours is admissible with a probability that tends to one. For `c = 1` these are
the ordinary partitions, each with the same probability.
-/
noncomputable section
namespace SignLaws.Master
open Hopkins OPAC038 OPAC038.AllScale Finset Filter Topology Colours Growth

/-- The condition on one column in degree `n`: it has at least `2d` parts one, and what
remains after deleting `d - 1` of them belongs to the good set. -/
def Suitable [Palette] (γ : ℝ) (l : List Part) (o : Bool) (n : ℕ) (f : ℕ → ℕ) : Prop :=
  2*degree γ id l o n ≤ f 1 ∧
    Palette.bad (n - (degree γ id l o n-1)) (f - onesProfile (degree γ id l o n-1)) = false

/-- Suitable columns with convergent multiplicities satisfy the hypothesis of the formula. -/
theorem admissible_of [Palette] {γ : ℝ} {l : List Part} {o : Bool} {n : ℕ → ℕ} {x : ℕ → ℝ}
    {f : ℕ → ℕ → ℕ} (h : ∀ i, Profile (n i) (f i)) (s : ∀ᶠ i in atTop, Suitable γ l o (n i) (f i))
    (lim : ProfileLimit (Hopkins.stretch Limit.alpha) x n f) : Admissible γ n l o x f :=
  ⟨h,s.mono fun _ h => h.1,s.mono fun _ h => h.2,lim⟩

theorem degree_small [Palette] {γ : ℝ} {l : List Part} {o : Bool} (h0 : 0 < γ)
    (hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q) :
    Tendsto (fun n => ((2*degree γ id l o n:ℕ):ℝ)/√n) atTop (𝓝 0) := by
  obtain ⟨C,C0,hC⟩ := degree_bound (n := id) h0 tendsto_id hl o
  have g : Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop := by
    have rt : Tendsto (fun x : ℝ => √x) atTop atTop :=
      tendsto_atTop.mpr fun b => (eventually_ge_atTop (b^2)).mono fun _ h => Real.le_sqrt_of_sq_le h
    exact (rt.comp rt).comp tendsto_natCast_atTop_atTop
  have z := (tendsto_const_nhds (x := 2*(C*(c γ*√(√(pal:ℝ)))))).div_atTop g
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ z
  filter_upwards [hC,g.eventually (eventually_gt_atTop 0)] with n hn g0
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.mp g0
  have e : goal γ (pal*id n) = c γ*√(√(pal:ℝ))*√(√(n:ℝ)) := by
    unfold goal M
    rw [id,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_mul (Real.sqrt_nonneg _),mul_assoc]
  rw [e] at hn
  rw [div_le_div_iff₀ s0 g0]
  have sq := Real.mul_self_sqrt s0.le
  push_cast
  calc 2*(degree γ id l o n:ℝ)*√(√(n:ℝ)) ≤ 2*(C*(c γ*√(√(pal:ℝ))*√(√(n:ℝ))))*√(√(n:ℝ)) := by gcongr
    _ = 2*(C*(c γ*√(√(pal:ℝ))))*(√(√(n:ℝ))*√(√(n:ℝ))) := by ring
    _ = _ := by rw [sq]

theorem suitable_few [Palette] (rare : Rare) {γ : ℝ} (h0 : 0 < γ) {l : List Part} {o : Bool}
    (hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q) : Few pal (fun n F => ¬ Suitable γ l o n (tot F)) := by
  let i : Fin pal := ⟨0,pal_pos⟩
  let d := degree γ id l o
  have small : Tendsto (fun n => ((2*d n:ℕ):ℝ)/√n) atTop (𝓝 0) := degree_small h0 hl
  have grow : Tendsto (fun n => n-(d n-1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega) (Limit.shift_growth small).2.2
  have first := many_ones pal_pos i (fun n => 2*d n) small
  have second : Few pal (fun n F => d n - 1 ≤ F i 1 ∧
      ¬ Palette.bad (n-(d n-1)) (tot F - onesProfile (d n-1)) = false) := by
    refine few_of (rare.comp grow) ?_
    filter_upwards [(Limit.shift_growth small).2.1] with n hn
    have hn' : d n - 1 ≤ n := by have : 2*d n < n := hn; omega
    have a := less_ones (c:=pal) (n:=n) i (d n-1) hn'
      (fun f => ¬ Palette.bad (n-(d n-1)) f = false)
    have p := (coloured_law pal_pos).pp (n-(d n-1))
    have m : (coloured pal (n-(d n-1)):ℝ) ≤ coloured pal n := by
      exact_mod_cast (coloured_law pal_pos).mono (Nat.sub_le _ _)
    refine (Nat.cast_le.mpr a).trans ?_
    show _ ≤ (coloured pal n:ℝ)*((num pal (n-(d n-1)) _:ℝ)/coloured pal (n-(d n-1)))
    rw [mul_div_assoc',le_div_iff₀ p,mul_comm]
    exact mul_le_mul_of_nonneg_right m (Nat.cast_nonneg _)
  refine (first.or second).mono (Eventually.of_forall fun n F _ h => ?_)
  by_contra w
  push_neg at w
  obtain ⟨w1,w2⟩ := w
  have t : F i 1 ≤ tot F 1 := single_le_sum (f:=fun x => F x 1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have w1' : 2*d n ≤ F i 1 := w1
  apply h
  refine ⟨w1'.trans t,?_⟩
  by_contra b
  exact b (w2 (by omega))

/-- For every number `c ≥ 1` of colours almost all tuples of partitions give a column that is
admissible for the master formula. -/
theorem admissible_share (c : ℕ) (hc : 0 < c) {γ : ℝ} (h0 : 0 < γ) {l : List Part} {o : Bool}
    (hl : ∀ c ∈ l, 0 < c.m ∧ 0 < c.q) :
    letI := palette c hc
    Few c (fun n F => ¬ Suitable γ l o n (tot F)) :=
  @suitable_few (palette c hc) (palette_rare c hc) γ h0 l o hl

end SignLaws.Master
