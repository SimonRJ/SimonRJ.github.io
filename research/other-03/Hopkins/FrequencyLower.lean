import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Hopkins.RandomBlock

/-!
# Radial decay and a fine angular mesh

On the selected band the radial power has a fixed positive lower bound.
Using the midpoints of equal angular intervals gives a covering by at most
131072 M²⁰ nodes at the required precision.
-/
noncomputable section
namespace Hopkins
open Real

private theorem frequency_scale {M : ℕ} (hm : 2 ≤ M) : 4 ≤ (M:ℝ)^20 := by
  have ht : (2:ℝ) ≤ M := by exact_mod_cast hm
  exact le_trans (by norm_num : (4:ℝ) ≤ 2^20)
    (pow_le_pow_left₀ (by norm_num) ht 20)

private theorem radial_power_min {N : ℝ} (hN : 4 ≤ N)
    {k : ℕ} (hk : (k:ℝ) ≤ 4*N) :
    Real.exp (-16) ≤ (1 - 2/N)^k := by
  have hp : 0 < N := by linarith
  have hs : 0 ≤ 1 - 2/N := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have he : Real.exp (-(4/N)) ≤ 1 - 2/N := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hs)
    field_simp
    rw [le_div_iff₀ (mul_pos hp hp)]
    nlinarith
  calc
    _ ≤ Real.exp ((k:ℝ)*(-(4/N))) := by
      rw [Real.exp_le_exp,mul_neg,← mul_div_assoc,le_neg,div_le_iff₀ hp]
      linarith
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he _

theorem frequency_lower {M k : ℕ} (hM : 2 ≤ M) (hk : M^20 ≤ k) (hk' : k ≤ 4*M^20)
    {s P c : ℝ} (hc : 0 < c) (hs : 1/2 ≤ |s|) (hp : c ≤ |P|) :
    (Real.exp (-16)*c/320)/(M:ℝ)^9 ≤
      |((M:ℝ)^11/40) * (1-2/(M:ℝ)^20)^k * s / k * P| := by
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk₁ : (M:ℝ)^20 ≤ k := by exact_mod_cast hk
  have hk₂ : (k:ℝ) ≤ 4*(M:ℝ)^20 := by exact_mod_cast hk'
  have hk₀ := (pow_pos hM' 20).trans_le hk₁
  have hr := radial_power_min (frequency_scale hM) hk₂
  rw [abs_mul,abs_div,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)^11/40),
    abs_of_nonneg ((Real.exp_pos _).le.trans hr),abs_of_nonneg hk₀.le]
  calc
    _ = ((M:ℝ)^11/40) * Real.exp (-16) * (1/2) / (4*(M:ℝ)^20) * c := by
      field_simp
      ring
    _ ≤ ((M:ℝ)^11/40) * Real.exp (-16) * (1/2) / (k:ℝ) * c := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hk₀ hk₂) hc.le
    _ ≤ _ := by
      have := (Real.exp_pos _).trans_le hr
      gcongr

private theorem unit_direction_midpoint_mesh (K : ℕ) (hK : π ≤ (K:ℝ)) :
    ∃ A : Finset ℂ, A.card ≤ K ∧ (∀ ζ ∈ A, ‖ζ‖ = 1) ∧
      ∀ z : ℂ, ∃ ζ ∈ A, ‖ζ - Complex.exp ((z.arg:ℂ) * Complex.I)‖ ≤ 2*π / K := by
  classical
  let N : ℝ := K
  let θ (i : ℕ) := π - 2 * π * i / N - π / N
  let node (i : ℕ) := Complex.exp (((θ i):ℂ) * Complex.I)
  refine ⟨(Finset.range K).image node, Finset.card_image_le.trans (Finset.card_range _).le,
    ?_,?_⟩
  · intro ζ hζ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hζ
    exact Complex.norm_exp_ofReal_mul_I _
  intro z
  have hπ : 0 < 2 * π := by positivity
  have hN : 0 < N := pi_pos.trans_le hK
  let x := (π - z.arg) * N / (2*π)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (sub_nonneg.mpr
    (Complex.arg_le_pi z)) hN.le) hπ.le
  have hx' : x < N := by
    rw [show x = _ from rfl,div_lt_iff₀ hπ,mul_comm (π - z.arg)]
    exact mul_lt_mul_of_pos_left (by linarith [Complex.neg_pi_lt_arg z]) hN
  let i := ⌊x⌋₊
  have hi : i < K := (Nat.floor_lt hx).mpr hx'
  have hlo : 0 ≤ (π - 2 * π * i / N) - z.arg := by
    have h := (le_div_iff₀ hπ).mp (Nat.floor_le hx)
    rw [sub_right_comm,sub_nonneg,div_le_iff₀ hN,mul_comm (2 * π)]
    exact h
  have hhi : (π - 2 * π * i / N) - z.arg ≤ 2*π/N := by
    have h := (div_lt_iff₀ hπ).mp (Nat.lt_floor_add_one x)
    rw [sub_right_comm,sub_le_iff_le_add,← add_div,le_div_iff₀ hN]
    change (π - z.arg) * N ≤ 2 * π + 2 * π * (⌊x⌋₊:ℝ)
    linarith
  have hθ : |θ i - z.arg| ≤ π / N := by
    rw [abs_le]
    unfold θ
    rw [mul_div_assoc (2:ℝ) π N] at hhi
    constructor <;> linarith
  let u : ℂ := ((θ i - z.arg:ℝ):ℂ) * Complex.I
  have hu : ‖u‖ ≤ π/N := by
    rw [show u = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    exact hθ
  have hnode : node i = Complex.exp u * Complex.exp ((z.arg:ℂ) * Complex.I) := by
    unfold node u
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,sub_add_cancel]
  refine ⟨node i,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,?_⟩
  rw [hnode,← sub_one_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hb := Complex.norm_exp_sub_one_le (hu.trans ((div_le_one hN).mpr hK))
  exact hb.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold N;ring))

theorem fine_mesh {M : ℕ} (hm : 2 ≤ M) :
    ∃ A : Finset ℂ, (A.card : ℝ) ≤ 131072*(M:ℝ)^20 ∧ (∀ ζ ∈ A, ‖ζ‖ = 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 - 2/(M:ℝ)^20 →
        ∃ ζ ∈ A, ‖(((1-2/(M:ℝ)^20:ℝ):ℂ)*ζ)-z‖ ≤ (1/(M:ℝ)^20)/16384 := by
  let K : ℕ := 131072 * M^20
  have hK : (K:ℝ) = 131072*(M:ℝ)^20 := by unfold K; push_cast; rfl
  have hN := frequency_scale hm
  have h : π ≤ (K:ℝ) := by rw [hK]; linarith [pi_le_four]
  obtain ⟨A,hA,hu,ha⟩ := unit_direction_midpoint_mesh K h
  refine ⟨A,(Nat.cast_le.mpr hA).trans_eq hK,hu,?_⟩
  intro z hz
  obtain ⟨ζ,hζ,hb⟩ := ha z
  refine ⟨ζ,hζ,?_⟩
  have he : ‖z‖ ≤ 1 := by rw [hz]; exact sub_le_self _ (by positivity)
  rw [← hz]
  conv_lhs => arg 1; arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) he).trans (hb.trans ?_)
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hK]
  rw [div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right pi_le_four (pow_pos hM 20).le]

end Hopkins
