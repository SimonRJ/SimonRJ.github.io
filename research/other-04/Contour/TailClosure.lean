import Contour.CorePhase

noncomputable section
variable [Contour.Tilt.Setup]
open MeasureTheory Real Finset UnitAddTorus
open scoped ComplexConjugate
namespace Contour
open OPAC038
open Torus Torus.Chart Torus.Spread Torus.Deformation Tilt Tilt.Growth Tilt.Sweep
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
namespace TailTest
open WindowLaw Pivot Reflection EqualBlock Tilt.Damping Tilt.Pairs Tilt.Combined
local instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
variable {r u d n M K : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}
open Filter Topology

/-!
A test of the single-threshold tail criterion. The pivot path is unchanged
in its radii when any suffix outside the first block is rotated. This
symmetry has very different effects on the envelope and on the density.
-/

def harmonic (K : ℕ) := ∑ i ∈ range K, 1/((i:ℝ)+1)

theorem doubling (j : ℕ) : harmonic (2^j) ≤ (j:ℝ)+1 := by
  induction j with
  | zero => simp [harmonic]
  | succ j ih =>
    have a : ∑ i ∈ Ico ((2:ℕ)^j) (2^(j+1)), 1/((i:ℝ)+1) ≤ 1 := by
      have h := sum_le_card_nsmul (Ico (2^j) (2^(j+1)) : Finset ℕ)
        (fun i => 1/((i:ℝ)+1)) ((1:ℝ)/(2:ℝ)^j) (fun i hi =>
          one_div_le_one_div_of_le (by positivity) (by
            have c : (2:ℝ)^j ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
            linarith))
      rw [Nat.card_Ico,show 2^(j+1)-2^j=2^j by rw [pow_succ];omega,nsmul_eq_mul] at h
      push_cast at h
      exact h.trans (by rw [mul_one_div,div_self (by positivity)])
    unfold harmonic at *
    rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ j))]
    push_cast
    linarith only [a,ih]

theorem index_le (S : Sampling (index u) n M) : (index u:ℝ) ≤ Saddle.T M := by
  let j := 8*index u-3
  have b : (2:ℝ)^j ≤ rt M := (show (2:ℝ)^j ≤ M by exact_mod_cast (size_bracket S).1).trans (rt_low M)
  have c : 2*(index u:ℝ) ≤ j := by
    have := S.big
    exact_mod_cast (show 2*index u ≤ j by unfold j;omega)
  have m := log_le_log (by positivity) b
  rw [log_pow] at m
  have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at a
  unfold Saddle.T
  linarith only [m,c,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j)]

end TailTest

open WindowLaw Pivot

/-!
Finite geometric bounds keep the frequency loss inside the integral.
The error tends to zero even at a zero of a trace. No log or nonzero
hypothesis on the actual trace is needed.
-/
namespace Weighted
open WindowLaw Pivot Tilt.Damping Tilt.Combined Filter Topology
variable {r n M m k : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

end Weighted

open WindowLaw Pivot
end Contour

namespace Contour
open OPAC038
namespace Outlier
open Tilt Tilt.Moments Torus Clipped
variable {N d M n : ℕ} {R x u : ℝ} {I : Finset (Fin N)} {X : Fin N → ℝ} {f : ℕ → ℕ}

/-- Arguments use turns. The factor 2π is included in the frequency. -/
def omegaK (k : ℕ) : ℝ := k * (2 * π)
def loss (t : ℝ) := 1-cos t

theorem nonneg (t : ℝ) : 0 ≤ loss t := sub_nonneg.mpr (cos_le_one t)

theorem taylor (a : |x| ≤ 1) : x^2/4 ≤ loss x ∧ loss x ≤ x^2 ∧ |sin x - x| ≤ x^2 := by
  have p := abs_nonneg x
  have b : |x|^4 ≤ x^2 := by
    rw [show |x|^4 = |x|^2 * |x|^2 by ring,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_abs x])
  have t := abs_le.mp (cos_bound a)
  have c : |x^3| ≤ x^2 := by
    rw [abs_pow,pow_succ,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) a
  unfold loss
  have z := abs_le.mp (sin_bound a)
  refine ⟨by linarith [t.2,sq_nonneg x],by linarith [t.1,sq_nonneg x],?_⟩
  exact abs_le.mpr ⟨by linarith [(abs_le.mp c).2,z.1,sq_nonneg x],
    by linarith [(abs_le.mp c).1,z.2,sq_nonneg x]⟩

theorem sine_charge (y t : ℝ) : y*|sin t| ≤ 2*loss t + y^2/4 := by
  unfold loss
  nlinarith only [sq_nonneg (y-2*|sin t|),sq_abs (sin t),sin_sq_add_cos_sq t,sq_nonneg (1-cos t)]

theorem cos_local (q : 0 ≤ u) (v : u*R ≤ 1/100) (b : |x| ≤ R) :
    99/100 ≤ cos (u*x) ∧ |sin (u*x)-u*x| ≤ (u*R)/100 := by
  have d : |u*x| ≤ u*R := by
    rw [abs_mul,abs_of_nonneg q]
    exact mul_le_mul_of_nonneg_left b q
  have z := taylor (d.trans (v.trans (by norm_num)))
  have a : (u*x)^2 ≤ u*R/100 := by
    rw [← sq_abs, sq]
    exact (mul_le_mul d (d.trans v) (abs_nonneg _) ((abs_nonneg _).trans d)).trans (by linarith)
  unfold loss at z
  exact ⟨by linarith [z.2.1],z.2.2.trans a⟩

structure Narrow (R : ℝ) (X : Fin N → ℝ) (I : Finset (Fin N)) : Prop where
  pos : 0 < R
  card : 10 * Iᶜ.card ≤ N
  size : ∀ i ∈ I, |X i| ≤ R
  trace : |∑ i ∈ I, X i| ≤ (Iᶜ.card:ℝ)*R

theorem of_active (h : Cut R) {U : T N} (a : Active R U) :
    Narrow R (fun j => rel (U j-pivot R U)) (inside R U) := by
  refine ⟨h.pos,outliers h a,?_,trace_control h a⟩
  intro j hj
  rw [abs_rel,← dist_eq_norm]
  exact (mem_filter.mp hj).2

theorem Narrow.many (a : Narrow R X I) : 9*(N:ℝ) ≤ 10*I.card := by
  have w := a.card
  rw [card_compl,Fintype.card_fin] at w
  exact_mod_cast (by omega : 9*N ≤ 10*I.card)

theorem Narrow.sines (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100) :
    |∑ j ∈ I, sin (u*X j)| ≤ 11/100*N*(u*R) := by
  have e : |∑ j ∈ I, (sin (u*X j)-u*X j)| ≤ (I.card:ℝ)*(u*R/100) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul I _ (u*R/100)
      (fun j hj => (cos_local q v (a.size j hj)).2)
  rw [sum_sub_distrib,← Finset.mul_sum] at e
  have t : |u * ∑ j ∈ I, X j| ≤ u*(Iᶜ.card*R) := by
    rw [abs_mul,abs_of_nonneg q]
    exact mul_le_mul_of_nonneg_left a.trace q
  have c : (I.card:ℝ) ≤ N := by exact_mod_cast (show I.card ≤ N by simpa using card_le_univ I)
  have b : 10*(Iᶜ.card:ℝ) ≤ N := by exact_mod_cast a.card
  have p := mul_nonneg q a.pos.le
  have s := abs_add_le (∑ j ∈ I, sin (u*X j) - u*∑ j ∈ I, X j) (u * ∑ j ∈ I, X j)
  rw [sub_add_cancel] at s
  linarith only [e,t,s,mul_le_mul_of_nonneg_right c p,mul_le_mul_of_nonneg_right b p]

theorem Narrow.cosines (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100) :
    89/100*N ≤ ∑ j ∈ I, cos (u*X j) := by
  have t := sum_le_sum (s:=I) (fun j hj => (cos_local q v (a.size j hj)).1)
  rw [sum_const,nsmul_eq_mul] at t
  linarith only [t,a.many,Nat.cast_nonneg (α:=ℝ) N]

def gain (X : Fin N → ℝ) (I : Finset (Fin N)) (x u : ℝ) :=
  ∑ j ∈ I, (loss (u*(x-X j))-loss (u*X j))

theorem split_gain (X : Fin N → ℝ) (I : Finset (Fin N)) (x u : ℝ) :
    gain X I x u = loss (u*x) * ∑ j ∈ I, cos (u*X j) -
      sin (u*x) * ∑ j ∈ I, sin (u*X j) := by
  rw [gain,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_sub,loss,loss,loss,cos_sub]
  ring

theorem Narrow.one (a : Narrow R X I) (q : 0 ≤ u) (v : u*R ≤ 1/100) (x : ℝ) :
    N * (67/100 * loss (u*x) - 11/400*(u*R)^2) ≤ gain X I x u := by
  rw [split_gain]
  have z := (le_abs_self (sin (u*x)*∑ j ∈ I, sin (u*X j))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (a.sines q v) (abs_nonneg _)))
  linarith only [z,mul_le_mul_of_nonneg_left (a.cosines q v) (nonneg (u*x)),
    mul_le_mul_of_nonneg_left (sine_charge (u*R) (u*x)) (Nat.cast_nonneg (α:=ℝ) N)]

variable {J : ℕ}

/-- High band, from J+1 through the proved support cutoff. -/
def band (d J : ℕ) := Ico (J+1) (cutoff d+1)

def cost (d J : ℕ) (f : ℕ → ℕ) (x : ℝ) :=
  ∑ k ∈ band d J, (f k:ℝ) * loss (omegaK k*x)

def energy (d J : ℕ) (f : ℕ → ℕ) (R : ℝ) :=
  ∑ k ∈ band d J, (f k:ℝ) * (omegaK k*R)^2

def Small (d : ℕ) (R : ℝ) := (cutoff d:ℝ)*R ≤ Chord.amp/1000000

theorem freq_nn (k : ℕ) : 0 ≤ omegaK k := by unfold omegaK;positivity

theorem small_frequency (p : 0 < R) (s : Small d R) {k : ℕ} (h : k ∈ band d J) :
    omegaK k * R ≤ 1/100 := by
  have t : k ≤ cutoff d := Nat.le_of_lt_succ (mem_Ico.mp h).2
  have b := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ cutoff d by exact_mod_cast t) p.le
  have e := mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p.le)
  unfold Small at s
  unfold omegaK
  linarith only [b,s,e,Chord.amp_small]

theorem cost_nn (d J : ℕ) (f : ℕ → ℕ) (x : ℝ) : 0 ≤ cost d J f x :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (nonneg _)

theorem energy_eq (t : J ≤ cutoff d) (f : ℕ → ℕ) (R : ℝ) :
    energy d J f R = (2*π*R)^2 * (empirical 1 (cutoff d) f - empirical 1 J f) := by
  unfold energy band empirical
  rw [← Finset.sum_Ico_add',← Finset.sum_Ico_eq_sub _ t,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  unfold omegaK
  push_cast
  ring

theorem energy_le (hd : 64 ≤ d) (g : Estimates d f) (t : J ≤ cutoff d) (R : ℝ) :
    (col:ℝ)^2 * energy d J f R ≤ 6400*(scale d:ℝ)^3 * R^2 := by
  rw [energy_eq t]
  have a : (col:ℝ)^2 * (empirical 1 (cutoff d) f - empirical 1 J f) ≤ 100*(scale d:ℝ)^3 := by
    have b : 0 ≤ empirical 1 J f := by
      unfold empirical
      exact sum_nonneg fun _ _ => by positivity
    have z := moment_bound hd g (m:=1) (by decide)
    norm_num at z
    linarith [show 0 ≤ (scale d:ℝ)^3 by positivity, mul_nonneg (sq_nonneg (col:ℝ)) b]
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans
  have p := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  linarith only [mul_le_mul_of_nonneg_right p (show 0 ≤ (scale d:ℝ)^3 * R^2 by positivity)]

def unit (x : ℝ) : Chord.Circle :=
  ⟨Complex.exp (Complex.ofReal (2*π*x) * Complex.I),Complex.norm_exp_ofReal_mul_I (2*π*x)⟩

theorem chord_identity (x : ℝ) (k : ℕ) :
    Chord.D (unit x).val k ^ 2 = 2 * loss (omegaK k*x) := by
  have e : (unit x).val ^ k = Complex.exp (Complex.ofReal (omegaK k*x) * Complex.I) := by
    simp only [unit,← Complex.exp_nat_mul]
    congr 1
    unfold omegaK
    push_cast
    ring
  unfold Chord.D
  rw [e,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I,Complex.normSq_one,map_one,mul_one,
    Complex.exp_ofReal_mul_I_re,loss]
  ring

theorem room (_hd : 64 ≤ d) : 4*scale d ≤ cutoff d := by
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Passing to the length of a single colour costs one factor. -/
theorem level_col {L K : ℕ} (e : L = col*K) (z : ℂ) :
    Chord.level L z ≤ col * Chord.level K z := by
  unfold Chord.level
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _),mul_one]
  apply min_le_min col_one
  rw [e]
  push_cast
  rw [mul_assoc]

theorem detect (hd : 64 ≤ d) (g : Estimates d f) (j : col*J ≤ scale d) (x : ℝ) :
    Chord.amp * scale d * (Chord.level (scale d) (unit x).val)^2 ≤
      262144 * (col:ℝ)^2 * cost d J f x := by
  obtain ⟨K,eK⟩ := g.whole
  have cp := col_pos
  have l : 2^d ≤ K := by
    apply Nat.le_of_mul_le_mul_left _ cp
    rw [← eK]
    refine le_trans ?_ (scale_low d)
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=col)).le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := col_wide g.wide; omega)
  have v := g.angular (unit x) K l eK.symm.le
  have jk : J ≤ K := Nat.le_of_mul_le_mul_left (eK ▸ j) cp
  have ks : K ≤ scale d := by rw [eK]; exact Nat.le_mul_of_pos_left _ cp
  have m : Ico (2*K) (4*K) ⊆ band d J := by
    intro k hk
    have t := room hd
    have p : 0 < K := lt_of_lt_of_le (by positivity) l
    rw [band,mem_Ico]
    rw [mem_Ico] at hk
    omega
  have y : ∑ k ∈ Ico (2*K) (4*K), (f k:ℝ)*Chord.D (unit x).val k ^2 ≤
      2 * cost d J f x := by
    unfold cost
    rw [Finset.mul_sum]
    apply le_trans (b:=∑ k ∈ Ico (2*K) (4*K), 2*((f k:ℝ)*loss (omegaK k*x)))
    · apply sum_le_sum
      intro k _
      rw [chord_identity]
      exact le_of_eq (by ring)
    · exact sum_le_sum_of_subset_of_nonneg m (fun _ _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (nonneg _)))
  have lv : 0 ≤ Chord.level (scale d) (unit x).val := le_min zero_le_one (by positivity)
  have q := pow_le_pow_left₀ lv
    (level_col eK (unit x).val) 2
  rw [mul_pow] at q
  have r := mul_le_mul_of_nonneg_left q
    (mul_nonneg Chord.amp_pos.le (Nat.cast_nonneg (α:=ℝ) (scale d)))
  have w := mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left y (by norm_num)))
    (sq_nonneg (col:ℝ))
  linarith only [r,w]

theorem near_cost (d J : ℕ) (f : ℕ → ℕ) (p : 0 < R) (out : R ≤ |x|)
    (near : (cutoff d:ℝ)*|2*π*x| ≤ 1) : energy d J f R ≤ 4*cost d J f x := by
  unfold energy cost
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  have c : (k:ℝ) ≤ cutoff d := by exact_mod_cast Nat.le_of_lt_succ (mem_Ico.mp hk).2
  have t : |omegaK k*x| ≤ 1 := by
    rw [omegaK,mul_assoc,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
    exact (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans near
  have b : (omegaK k*R)^2 ≤ (omegaK k*x)^2 := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ p.le out 2) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (b.trans
    (show (omegaK k*x)^2 ≤ 4*loss (omegaK k*x) by linarith only [(taylor t).1]))
    (Nat.cast_nonneg (α:=ℝ) (f k))]

theorem far_level (hd : 64 ≤ d) (turn : |x| ≤ 1/2)
    (far : 1 ≤ (cutoff d:ℝ)*|2*π*x|) :
    (scale d:ℝ) ≤ 2 * (cutoff d:ℝ) * Chord.level (scale d) (unit x).val := by
  have p : 1 ≤ (cutoff d:ℝ) := by exact_mod_cast (range_cut hd).1
  have t : 0 < (cutoff d:ℝ) := by linarith
  have a : 0 ≤ 1/(cutoff d:ℝ) := by positivity
  have b : 1/(cutoff d:ℝ) ≤ 1 := (div_le_iff₀ t).mpr (by linarith)
  have v : 1/(cutoff d:ℝ) ≤ |2*π*x| := by
    rw [div_le_iff₀ t,mul_comm]
    exact far
  have h : |2*π*x| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    linarith only [mul_le_mul_of_nonneg_left turn pi_pos.le]
  have y := cos_le_cos_of_nonneg_of_le_pi a h v
  rw [cos_abs] at y
  have z := (taylor (show |1/(cutoff d:ℝ)| ≤ 1 by rwa [abs_of_nonneg a])).1
  have w := chord_identity x 1
  simp only [Chord.D,pow_one,omegaK,Nat.cast_one,one_mul,loss] at w
  unfold loss at z
  have e : 1/(cutoff d:ℝ) ≤ 2*‖(unit x).val-1‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [w,y,z,sq_nonneg (1/(cutoff d:ℝ))]
  rw [div_le_iff₀ t] at e
  rw [Chord.level,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2*(cutoff d:ℝ))]
  apply le_min
  · have r : 4*(scale d:ℝ) ≤ cutoff d := by exact_mod_cast room hd
    linarith
  · linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (scale d))]

theorem far_cost (hd : 64 ≤ d) (g : Estimates d f) (j : col*J ≤ scale d)
    (p : 0 < R) (s : Small d R) (turn : |x| ≤ 1/2)
    (far : 1 ≤ (cutoff d:ℝ)*|2*π*x|) : energy d J f R ≤ 4*cost d J f x := by
  have a := far_level hd turn far
  have b := detect hd g j x
  have pc : 0 < (cutoff d:ℝ) := by exact_mod_cast (range_cut hd).1
  have pl := Nat.cast_nonneg (α:=ℝ) (scale d)
  have c : J ≤ cutoff d := (Nat.le_mul_of_pos_left _ col_pos).trans (j.trans (by have := room hd;omega))
  have e := energy_le hd g c R
  have m := Chord.amp_pos
  have z : ((cutoff d:ℝ)*R)^2 ≤ Chord.amp/1000000000000 := by
    have t := pow_le_pow_left₀ (mul_nonneg pc.le p.le) s 2
    linarith only [t,mul_le_mul_of_nonneg_left Chord.amp_small m.le,m]
  have w : 6400*(scale d:ℝ)^3*((cutoff d:ℝ)*R)^2 ≤
      Chord.amp*(scale d:ℝ)^3/262144 := by
    linarith only [mul_le_mul_of_nonneg_left z (pow_nonneg pl 3),mul_nonneg m.le (pow_nonneg pl 3)]
  have cp : (0:ℝ) < (col:ℝ)^2 := pow_pos (by exact_mod_cast col_pos) 2
  apply le_of_mul_le_mul_left _ cp
  apply e.trans
  apply le_of_mul_le_mul_left _ (pow_pos pc 2)
  have al := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pl a 2) (mul_nonneg m.le pl)
  have bl := mul_le_mul_of_nonneg_left b (sq_nonneg (cutoff d:ℝ))
  linarith only [w,al,bl]

theorem floor_cost (hd : 64 ≤ d) (g : Estimates d f) (j : col*J ≤ scale d)
    (p : 0 < R) (s : Small d R) (out : R ≤ |x|) (turn : |x| ≤ 1/2) :
    energy d J f R ≤ 4*cost d J f x := by
  rcases le_total ((cutoff d:ℝ)*|2*π*x|) 1 with t|t
  · exact near_cost d J f p out t
  · exact far_cost hd g j p s turn t

open Sweep Growth
variable {u₀ : ℕ} {H : ℝ}

/-- The top cutoff in turns, with the fixed multiplier H absorbing
    conversion from radians and the quadratic normalisation. The number of
    colours compensates the smaller second moment. -/
def radius (M : ℕ) (H : ℝ) := col * H * Saddle.startBlock M / ((rt M)*√(rt M))

theorem amp_floor : 1/1024 ≤ Chord.amp := by
  have a : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num)
    (by norm_num)).trans (by norm_num)
  have z := pow_le_pow_left₀ (exp_pos _).le a 8
  rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(1/2) = 4 by norm_num] at z
  rw [Chord.amp,exp_neg,← one_div,div_right_comm]
  exact (le_div_iff₀ (exp_pos _)).mpr (by linarith)

theorem top_small (h : Saddle.threshold ≤ u₀) (S : Sampling (index u₀) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M) : Small (index u₀) (radius M H) := by
  let t := Saddle.T M
  let l := scale (index u₀)
  have big : (10000:ℝ)^3 ≤ t := Saddle.large h S
  have pt : 0 < t := by linarith
  have mp : 0 < (rt M) := rt_pos (by have := big_M S;omega)
  have a : (Saddle.startBlock M:ℝ) ≤ √(rt M) / t^5 :=
    by simpa only [Saddle.startBlock,Nat.cast_pow,Nat.cast_ofNat] using
      (first_bounds h S).1
  have b : (l:ℝ) ≤ 5*(rt M) := S.rt_lower
  have c : 82+48*(index u₀:ℝ) ≤ 130*t := by
    have e : (index u₀:ℝ) ≤ t := TailTest.index_le S
    linarith
  have d : (cutoff (index u₀):ℝ) ≤ 650*(rt M)*t := by
    unfold cutoff
    push_cast
    have v := mul_le_mul b c (by positivity) (by positivity)
    unfold l at v
    linarith only [v]
  have e : radius M H ≤ 1 / ((rt M)*t^3) := by
    rw [radius,div_le_div_iff₀ (by positivity) (by positivity)]
    have z := (le_div_iff₀ (by positivity : 0<t^5)).mp a
    have ct : (col:ℝ) ≤ t := by linarith only [Saddle.col_T S, Nat.cast_nonneg (α:=ℝ) col]
    have m := mul_le_mul_of_nonneg_right (mul_le_mul ct size pos.le pt.le)
      (show 0 ≤ (Saddle.startBlock M:ℝ) * rt M * t^3 by positivity)
    linarith only [m,mul_le_mul_of_nonneg_left z mp.le]
  unfold Small
  have p : 0 ≤ radius M H := by unfold radius;positivity
  apply (mul_le_mul d e p (by positivity)).trans
  apply le_trans (b:=(1/1024:ℝ)/1000000)
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000^3) big 2
    linarith only [mul_le_mul_of_nonneg_left k (mul_pos mp pt).le,mul_pos mp pt]
  · exact div_le_div_of_nonneg_right amp_floor (by norm_num)

def replace (X : Fin N → ℝ) (I : Finset (Fin N)) (j : Fin N) := if j ∈ I then X j else 0

def waveSum (X : Fin N → ℝ) (u : ℝ) :=
  ∑ i, Complex.exp (Complex.ofReal (u*X i)*Complex.I)

theorem square (X : Fin N → ℝ) (u : ℝ) :
    ‖waveSum X u‖^2 = ∑ i, ∑ j, cos (u*(X i-X j)) := by
  let z := fun i => Complex.exp (Complex.ofReal (u*X i)*Complex.I)
  have e (i j) : cos (u*(X i-X j)) = (z i * conj (z j)).re := by
    unfold z
    rw [← Complex.exp_conj,← Complex.exp_add]
    rw [← Complex.exp_ofReal_mul_I_re]
    congr 2
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  simp_rw [e,← Complex.re_sum,← Finset.mul_sum,← map_sum,← Finset.sum_mul,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl

def offsets (R : ℝ) (U : T N) (j : Fin N) := rel (U j - pivot R U)

theorem top_cut (h : Saddle.threshold ≤ u₀) (S : Sampling (index u₀) n M)
    (pos : 0 < H) (size : H ≤ Saddle.T M) : Cut (radius M H) := by
  have m := big_M S
  have mp : 0 < (rt M) := rt_pos (by omega)
  have cp := col_pos
  have p : 0 < radius M H := by unfold radius Saddle.startBlock;positivity
  have s := top_small h S pos size
  unfold Small at s
  have z : 1 ≤ (cutoff (index u₀):ℝ) := by exact_mod_cast (range_cut S.big).1
  exact ⟨p,by linarith only [s,Chord.amp_small,mul_le_mul_of_nonneg_right z p.le]⟩

theorem scale_energy (S : Sampling d n M) (hf : Profile n f) (g : Estimates d f)
    (H : ℝ) : (Saddle.startBlock M:ℝ)^2 * H^2 / 262144 ≤
      energy d (standard M) f (radius M H) := by
  have z := (cutoffs S (standard_range (big_M S))).2
  have l : standard M ≤ cutoff d := by have := room S.big;omega
  have b := high_floor S hf g (j:=standard M) (by omega)
  have mp : 0 < (rt M) := rt_pos (by have := big_M S;omega)
  have e := pow_le_pow_left₀ mp.le (show (rt M) ≤ 4*scale d from S.rt_upper) 3
  have cp : (0:ℝ) < col := by exact_mod_cast col_pos
  have k : (rt M)^3/262144 ≤ (col:ℝ)^2*(empirical 1 (cutoff d) f - empirical 1 (standard M) f) := by
    linarith only [b,e]
  have t : (rt M)^3 * radius M H ^2 = (col:ℝ)^2*((Saddle.startBlock M:ℝ)^2 * H^2) := by
    rw [radius,div_pow,mul_pow (rt M),sq_sqrt mp.le]
    field_simp
    ring
  rw [energy_eq l]
  apply le_of_mul_le_mul_left _ (pow_pos cp 2)
  rw [← mul_div_assoc,← t,mul_left_comm]
  have a : 1 ≤ π := by
    have q := Saddle.alpha_bounds.1
    rw [Saddle.alpha,le_div_iff₀ (by positivity)] at q
    have w : 1 ≤ √6 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have v : (radius M H)^2 ≤ (2*π*radius M H)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_left k (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right v (pow_nonneg mp.le 3)]

def drift (R : ℝ) (X : Fin N → ℝ) (I : Finset (Fin N)) (u : ℝ) :=
  ((Iᶜ.card:ℝ)*(u*R)^2/8 - ∑ i ∈ Iᶜ, loss (u*X i)) / N

def product (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) :=
  ∏ k ∈ band d J, ‖waveSum X (omegaK k)‖^(f k)

def exponent (d J : ℕ) (f : ℕ → ℕ) (R : ℝ) (X : Fin N → ℝ) (I : Finset (Fin N)) :=
  ∑ k ∈ band d J, (f k:ℝ)*(drift R X I (omegaK k)/2)

theorem exponent_eq (d J : ℕ) (f : ℕ → ℕ) (R : ℝ) (X : Fin N → ℝ) (I : Finset (Fin N)) :
    exponent d J f R X I =
      ((Iᶜ.card:ℝ)*energy d J f R/8 - ∑ j ∈ Iᶜ, cost d J f (X j))/(2*N) := by
  unfold exponent energy cost drift
  rw [Finset.mul_sum,Finset.sum_div,Finset.sum_comm (s:=Iᶜ),← sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  ring

def reference (d M : ℕ) (f : ℕ → ℕ) (H : ℝ) (U : T (Saddle.startBlock M)) :=
  product d (standard M) f (replace (offsets (radius M H) U) (inside (radius M H) U))

theorem pay {C P Q : ℝ} (a : 400 ≤ N) {m : ℕ} (p : 1 ≤ m)
    (budget : 4194304*(C+1) ≤ H^2) (q : 0 ≤ Q)
    (loss_bound : P ≤ exp (-((m:ℝ)*N*H^2)/4194304)*Q) :
    10000*(exp (C*N*m)*P) ≤ Q := by
  have t : (400:ℝ) ≤ (m:ℝ)*N := by
    have b : (400:ℝ) ≤ N := by exact_mod_cast a
    exact b.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p))
  have s : (10000:ℝ) ≤ exp ((m:ℝ)*N) := by
    have e : 201 ≤ exp ((m:ℝ)*N/2) := by linarith only [t,Real.add_one_le_exp ((m:ℝ)*N/2)]
    have u := pow_le_pow_left₀ (by norm_num) e 2
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(m*N/2) = (m:ℝ)*N by push_cast;ring] at u
    linarith only [u]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loss_bound
    (exp_pos _).le) (by norm_num : (0:ℝ)≤10000)).trans
  rw [← mul_assoc (exp _),← Real.exp_add,← mul_assoc]
  apply mul_le_of_le_one_left q
  apply (mul_le_mul_of_nonneg_right s (exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left budget (show 0 ≤ (m:ℝ)*N by positivity)]

/-- Complementary estimate when no short arc contains nine tenths. -/
theorem wrap_cost (d J : ℕ) (f : ℕ → ℕ) (x : ℝ) :
    cost d J f (rel (x:UnitAddCircle)) = cost d J f x := by
  have c := cast_rel (x:UnitAddCircle)
  obtain ⟨m,z⟩ := close_iff.mpr (show dist (rel (x:UnitAddCircle):UnitAddCircle)
    (x:UnitAddCircle) ≤ 0 by rw [c,dist_self])
  have w := sub_eq_zero.mp (abs_nonpos_iff.mp z)
  rw [w]
  apply sum_congr rfl
  intro k _
  rw [loss,loss,show omegaK k*(x+m) = omegaK k*x + (↑((k:ℤ)*m):ℝ)*(2*π) by
    unfold omegaK;push_cast;ring,Real.cos_add_int_mul_two_pi]

theorem outside_row (hd : 64 ≤ d) (g : Estimates d f) (j : col*J ≤ scale d)
    (p : 0 < R) (s : Small d R) (X : Fin N → ℝ)
    (wide : R < rad (turns X)) (i : Fin N) :
    N * energy d J f R / 40 ≤ ∑ k, cost d J f (X i-X k) := by
  let A := Finset.univ.filter fun k => dist (turns X i) (turns X k) ≤ R
  have few : 10*A.card < 9*N := by
    by_contra! e
    apply (not_le_of_gt wide)
    apply csInf_le (below _)
    refine ⟨p.le,turns X i,A,e,?_⟩
    intro k hk
    rw [dist_comm]
    exact (mem_filter.mp hk).2
  have many : (N:ℝ) ≤ 10*Aᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    exact_mod_cast (by omega : N ≤ 10*(N-A.card))
  have t (k) (hk : k ∈ Aᶜ) : energy d J f R ≤ 4*cost d J f (X i-X k) := by
    rw [← wrap_cost]
    apply floor_cost hd g j p s
    · rw [abs_rel,AddCircle.coe_sub,← dist_eq_norm]
      exact le_of_not_ge (fun e => (mem_compl.mp hk) (mem_filter.mpr ⟨mem_univ _,e⟩))
    · rw [abs_rel]
      simpa using (AddCircle.norm_le_half_period 1 (x:=((X i-X k:ℝ):UnitAddCircle)) one_ne_zero)
  have b := sum_le_sum t
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum] at b
  have e : 0 ≤ energy d J f R := sum_nonneg fun _ _ => by positivity
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun k => cost d J f (X i-X k))
    (Finset.subset_univ Aᶜ) (fun _ _ _ => cost_nn _ _ _ _)
  linarith only [a,b,mul_le_mul_of_nonneg_right many e]

def pairLoss (X : Fin N → ℝ) (u : ℝ) := ∑ i, ∑ j, loss (u*(X i-X j))

theorem pair_exact (X : Fin N → ℝ) (u : ℝ) :
    pairLoss X u = (N:ℝ)^2 - ‖waveSum X u‖^2 := by
  rw [square,pairLoss]
  simp only [loss,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem wide_sum (hd : 64 ≤ d) (g : Estimates d f) (j : col*J ≤ scale d)
    (p : 0 < R) (s : Small d R) (X : Fin N → ℝ) (wide : R < rad (turns X)) :
    (N:ℝ)^2 * energy d J f R/40 ≤ ∑ k ∈ band d J, (f k:ℝ)*pairLoss X (omegaK k) := by
  have a := sum_le_sum (s:=Finset.univ) (fun i _ => outside_row hd g j p s X wide i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have e : (∑ i, ∑ l, cost d J f (X i-X l)) =
      ∑ k ∈ band d J, (f k:ℝ)*pairLoss X (omegaK k) := by
    unfold cost pairLoss
    simp_rw [Finset.mul_sum]
    rw [sum_comm (s:=band d J)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [← e]
  linarith only [a]

end Outlier

end Contour

namespace Contour
open OPAC038
namespace Perturbed
open Torus Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d J M n t : ℕ} {R H u ε : ℝ} {f : ℕ → ℕ}
variable {X : Fin N → ℝ} {I : Finset (Fin N)}

/-- Perturb both sides, allowing zeros of the actual sum. -/
theorem transfer {A B A' B' : ℂ} {c : ℝ} (lo : -(1:ℝ)/2 ≤ c)
    (size : (N:ℝ)/2 ≤ ‖B‖) (nn : 0 ≤ ε) (small : ε ≤ 1/4)
    (a : ‖A'-A‖ ≤ N*ε) (b : ‖B'-B‖ ≤ N*ε)
    (h : ‖A‖ ≤ exp c * ‖B‖) :
    ‖A'‖ ≤ exp (c+12*ε)*‖B'‖ := by
  have ec : 1/2 ≤ exp c := by linarith only [lo,add_one_le_exp c]
  have e := (norm_sub_norm_le A' A).trans a
  rw [norm_sub_rev] at b
  have v := (norm_sub_norm_le B B').trans b
  have tb : (N:ℝ) ≤ 4*‖B'‖ := by
    linarith only [v,size,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) N)]
  have w := mul_le_mul_of_nonneg_right tb nn
  rw [exp_add,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_one_le_exp _) (norm_nonneg B')) (exp_pos c).le)
  linarith only [e,h,w,mul_le_mul_of_nonneg_left v (exp_pos c).le,
    mul_le_mul_of_nonneg_left w (exp_pos c).le,
    mul_le_mul_of_nonneg_right ec (mul_nonneg nn (norm_nonneg B'))]

theorem drift_floor (pn : 0 < N) (a : Narrow R X I) (u : ℝ) :
    -(1:ℝ)/2 ≤ drift R X I u / 2 := by
  have c : 10*(Iᶜ.card:ℝ) ≤ N := by exact_mod_cast a.card
  have w : ∑ i ∈ Iᶜ, loss (u*X i) ≤ (Iᶜ.card:ℝ)*2 := by
    have b (i) (_ : i ∈ Iᶜ) : loss (u*X i) ≤ 2 := by
      unfold loss;linarith [neg_one_le_cos (u*X i)]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ b
  have p : 0 < (N:ℝ) := by exact_mod_cast pn
  unfold drift
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ p]
  linarith only [w,c,p,show 0 ≤ (Iᶜ.card:ℝ)*(u*R)^2 by positivity]

/-- A half-depth margin suffices for all subsequent blocks. -/
def tol (M : ℕ) := 1/(rt M)^5

theorem gap (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    {k : ℕ} (hk : standard M < k) :
    6 * Saddle.T M ≤ (k:ℝ)*((rt M)^(-(2:ℝ)/3)/2) := by
  have z := Saddle.large h S
  have e := big_M S
  have m : 1 ≤ (rt M) := by exact_mod_cast rt_le (show 1 ≤ M by omega)
  have p : 0 < (rt M) := by linarith
  have q : 0 < Saddle.T M := by linarith
  have a := Saddle.scale_power z p
  have b : Saddle.T M ^ 3 ≤ (rt M)^((1:ℝ)/6) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul,← rpow_mul_natCast p.le,show (1:ℝ)/6*↑(2:ℕ)=1/3 by norm_num]
    exact a
  have c : (rt M)^((17:ℝ)/20) ≤ k := ((Nat.floor_lt (by positivity)).mp hk).le
  have d := b.trans (rpow_le_rpow_of_exponent_le m
    (by norm_num : (1:ℝ)/6 ≤ 17/20 + -2/3))
  rw [Real.rpow_add p] at d
  have w := d.trans (mul_le_mul_of_nonneg_right c (by positivity))
  have v : 12 ≤ Saddle.T M ^ 2 := (by norm_num : (12:ℝ) ≤ (10000^3)^2).trans
    (pow_le_pow_left₀ (by norm_num) z 2)
  linarith only [w,mul_le_mul_of_nonneg_right v q.le]

theorem later_decay (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    {k : ℕ} (hk : standard M < k) {b : ℝ} (hb : (rt M)^(-(2:ℝ)/3)/2 ≤ b) :
    exp (-((k:ℝ)*b)) ≤ 1/(rt M)^6 := by
  have p : 0 < (rt M) := rt_pos (by have := big_M S;omega)
  have w := (gap h S hk).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k))
  have e := exp_le_exp.mpr (neg_le_neg w)
  rw [exp_neg (6*Saddle.T M),Saddle.T,show (6:ℝ) = ↑(6:ℕ) by norm_num,Real.exp_nat_mul,
    Real.exp_log p,← one_div] at e
  exact e

theorem summed_later (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    {r k : ℕ} (hk : standard M < k) (hr : r ≤ M)
    (Z : Fin r → ℂ)
    (hz : ∀ i, ‖Z i‖ ≤ exp (-((rt M)^(-(2:ℝ)/3)/2))) :
    ‖∑ i, (Z i)^k‖ ≤ tol M := by
  have p : 0 < (rt M) := rt_pos (by have := big_M S;omega)
  have a (i : Fin r) (_ : i ∈ Finset.univ) : ‖Z i ^ k‖ ≤ 1/(rt M)^6 := by
    rw [norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) (hz i) k).trans
    rw [← Real.exp_nat_mul,mul_neg]
    exact later_decay h S hk le_rfl
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ _ a).trans
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ((show (r:ℝ) ≤ M by exact_mod_cast hr).trans (rt_low M)) (by positivity)).trans
  unfold tol
  exact le_of_eq (by field_simp;ring)

theorem cycle_error (S : Sampling d n M) (g : Estimates d f) (J : ℕ) :
    (∑ k ∈ Outlier.band d J, (f k:ℝ)*(12*tol M)) ≤ 1/(rt M) := by
  have e := big_M S
  have m : (2:ℝ)^24 ≤ rt M := (show (2:ℝ)^24 ≤ M by exact_mod_cast e).trans (rt_low M)
  have p : 0 < (rt M) := by linarith
  have q : (∑ k ∈ Outlier.band d J, (f k:ℝ)) ≤ empirical 1 (cutoff d) f := by
    apply le_trans (b:=∑ k ∈ Ico 1 (cutoff d+1), (f k:ℝ))
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
      intro k hk
      rw [Outlier.band,mem_Ico] at hk
      rw [mem_Ico];omega
    rw [sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel,empirical]
    apply sum_le_sum
    intro i _
    rw [Nat.add_comm 1 i]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by simp))
  have b : (∑ k ∈ Outlier.band d J, (f k:ℝ)) ≤ 12500 * (rt M)^3 := by
    have z := moment_bound S.big g (m:=1) (by decide)
    norm_num at z
    have c := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (scale d))
      (S.rt_lower : (scale d:ℝ) ≤ 5*rt M) 3
    have nn : 0 ≤ empirical 1 (cutoff d) f := by
      unfold empirical
      exact sum_nonneg fun _ _ => by positivity
    linarith only [q,z,c,show 0 ≤ (rt M)^3 by positivity,
      mul_le_mul_of_nonneg_right (one_le_pow₀ col_one : (1:ℝ) ≤ col^2) nn]
  rw [← Finset.sum_mul,tol]
  apply (mul_le_mul_of_nonneg_right b (by positivity)).trans
  field_simp
  rw [div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_right m (pow_nonneg p.le 4),pow_nonneg p.le 4]

theorem tol_small (S : Sampling d n M) : tol M ≤ 1/4 := by
  have z : (4:ℝ) ≤ rt M := rt_le (show 4 ≤ M by have := big_M S;omega)
  exact one_div_le_one_div_of_le (by norm_num) (z.trans
    (le_self_pow₀ (by linarith : 1 ≤ (rt M)) (by decide : 5 ≠ 0)))

end Perturbed

end Contour
