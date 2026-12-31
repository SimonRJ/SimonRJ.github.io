import SignLaws.LongTilt

/-!
# Large deviations for the beads of a random partition

The uniform distribution on the bead sets of the partitions of `n` is bounded by a power of `n`
times a law with independent beads.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long
open OPAC038 OPAC038.Singletons OPAC038.Tilt OPAC038.Tilt.ExactDegree

variable {n L : ℕ}

/-- The law with independent beads. -/
def ind (n L : ℕ) (B : Finset ℕ) : ℝ :=
  (∏ i ∈ B, occ n L i) * ∏ i ∈ range (2*n) \ B, (1 - occ n L i)

theorem ind_nonneg (n L : ℕ) (B : Finset ℕ) : 0 ≤ ind n L B :=
  mul_nonneg (prod_nonneg fun i _ => (occ_pos n L i).le)
    (prod_nonneg fun i _ => sub_nonneg.mpr (occ_lt n L i).le)

theorem ind_mean (n L : ℕ) (f g : ℕ → ℝ) :
    ∑ B ∈ (range (2*n)).powerset, ind n L B * ((∏ i ∈ B, f i) * ∏ i ∈ range (2*n) \ B, g i) =
      ∏ i ∈ range (2*n), (occ n L i * f i + (1 - occ n L i) * g i) := by
  rw [prod_add]
  refine sum_congr rfl fun B _ => ?_
  unfold ind
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

theorem occ_ratio (n L i : ℕ) : occ n L i = exp (-(site n i/L)) * (1 - occ n L i) := by
  unfold occ
  rw [exp_neg]
  have := exp_pos (site n i/L)
  field_simp

theorem empty_prod (L n : ℕ) :
    ∏ i ∈ range (2*n), (1 - occ n L i) = exp (-((n:ℝ)^2/2/L)) * (wall L n^2)⁻¹ := by
  rw [two_mul,prod_range_add]
  have hi : ∏ i ∈ range n, (1 - occ n L (n+i)) = (wall L n)⁻¹ := by
    unfold wall
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold occ
    have : site n (n+i) = (i:ℝ)+1/2 := by unfold site; push_cast; ring
    rw [this,exp_neg]
    have := exp_pos (((i:ℝ)+1/2)/L)
    field_simp
    ring
  have lo : ∏ i ∈ range n, (1 - occ n L i) =
      (∏ j ∈ range n, exp (-(((j:ℝ)+1/2)/L))) * (wall L n)⁻¹ := by
    unfold wall
    rw [← prod_inv_distrib,← prod_mul_distrib,← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    unfold occ
    have : site n (n-1-j) = -((j:ℝ)+1/2) := by
      unfold site
      rw [show n-1-j = n-(j+1) by omega,Nat.cast_sub (by omega)]; push_cast; ring
    rw [this,neg_div]
    have := exp_pos (-(((j:ℝ)+1/2)/L))
    field_simp
  have e : ∏ j ∈ range n, exp (-(((j:ℝ)+1/2)/L)) = exp (-((n:ℝ)^2/2/L)) := by
    rw [← exp_sum]
    congr 1
    rw [sum_neg_distrib,← sum_div]
    congr 2
    clear hi lo
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [hi,lo,e]
  ring

theorem beads_sub {B : Finset ℕ} (h : B ∈ beads n n) : B ⊆ range (2*n) := by
  have := (mem_powersetCard.mp (mem_filter.mp h).1).1
  rwa [← two_mul] at this

theorem ind_beads (hL : 0 < L) {B : Finset ℕ} (h : B ∈ beads n n) :
    ind n L B = exp (-((n:ℝ)/L)) * (wall L n^2)⁻¹ := by
  obtain ⟨c,s⟩ := mem_beads.mp h
  have a : ind n L B = (∏ i ∈ B, exp (-(site n i/L))) * ∏ i ∈ range (2*n), (1 - occ n L i) := by
    unfold ind
    rw [← prod_sdiff (beads_sub h),mul_comm (∏ i ∈ range (2*n) \ B, _),← mul_assoc,
      ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun i _ => occ_ratio n L i
  have t : (stair n : ℝ) = (n:ℝ)^2/2 - n/2 := by
    unfold stair
    clear a h c s
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,Nat.cast_add,ih]; push_cast; ring
  have q : ∑ i ∈ B, site n i = n - (n:ℝ)^2/2 := by
    unfold site
    rw [sum_add_distrib,sum_sub_distrib,← Nat.cast_sum,s,sum_const,sum_const,c]
    push_cast
    rw [t,nsmul_eq_mul,nsmul_eq_mul]
    ring
  rw [a,empty_prod L n,← exp_sum,sum_neg_distrib,← sum_div,q,← mul_assoc,← exp_add]
  congr 2
  ring

theorem chain {c P N M K S w : ℝ} (hc : 0 < c) (hP : 0 ≤ P) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (lower : K*w ≤ S) (key : c ≤ P*(100*N*w)*M) :
    K ≤ 100/c*(M*N)*P*S := by
  have q := mul_le_mul_of_nonneg_right key hK
  have r := mul_le_mul_of_nonneg_left lower (show 0 ≤ P*(100*N)*M by positivity)
  rw [show 100/c*(M*N)*P*S = (P*(100*N)*M*S)/c by ring,le_div_iff₀ hc]
  linarith

/-- The comparison of the uniform distribution with the independent law. -/
theorem compare : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ bad : Finset ℕ → Prop,
    (((beads n n).filter bad).card : ℝ) ≤ C * ((n:ℝ)+1)^4097 * p n *
      ∑ B ∈ (range (2*n)).powerset.filter bad, ind n (lengthScale n) B := by
  obtain ⟨c,hc,h⟩ := conditioning
  refine ⟨100/c,by positivity,fun n hn bad => ?_⟩
  have hL := length_positive hn
  set L := lengthScale n
  have l2 : ((L:ℝ))^2 ≤ 16*n := by exact_mod_cast length_sq n
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h := h n hn
  set S := ∑ B ∈ (range (2*n)).powerset.filter bad, ind n L B
  have wp : 0 < wall L n := prod_pos fun j _ => by positivity
  set w := exp (-((n:ℝ)/L)) * (wall L n^2)⁻¹
  have w0 : 0 < w := by positivity
  have lower : (((beads n n).filter bad).card : ℝ) * w ≤ S := by
    rw [← nsmul_eq_mul,← sum_const]
    rw [sum_congr rfl fun B hB => (ind_beads hL (mem_filter.mp hB).1).symm]
    refine sum_le_sum_of_subset_of_nonneg (fun B hB => ?_) fun B _ _ => ind_nonneg _ _ _
    have := mem_filter.mp hB
    exact mem_filter.mpr ⟨mem_powerset.mpr (beads_sub this.1),this.2⟩
  have zw : Z L n * exp (-((n:ℝ)/L)) ≤ (2*(L:ℝ)+1)^2 * w := by
    have a := wall_bound hL n
    have b := base_half hL
    have zp : 0 ≤ Z L n := by
      rw [Z_eq]; exact prod_nonneg fun j _ => (base_pos hL (by positivity)).le
    have b2 : 1 ≤ (2*(L:ℝ)+1)^2 * base L (1/2)^2 := by
      rw [← mul_pow]
      apply one_le_pow₀
      rwa [div_le_iff₀' (by positivity)] at b
    have a' : base L (1/2)^2 * Z L n ≤ (wall L n^2)⁻¹ := by
      rw [← one_div,le_div_iff₀' (by positivity)]; exact a
    have : Z L n ≤ (2*(L:ℝ)+1)^2 * (wall L n^2)⁻¹ :=
      calc Z L n = 1 * Z L n := (one_mul _).symm
        _ ≤ ((2*(L:ℝ)+1)^2 * base L (1/2)^2) * Z L n := mul_le_mul_of_nonneg_right b2 zp
        _ = (2*(L:ℝ)+1)^2 * (base L (1/2)^2 * Z L n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a' (by positivity)
    calc _ ≤ (2*(L:ℝ)+1)^2 * (wall L n^2)⁻¹ * exp (-((n:ℝ)/L)) :=
          mul_le_mul_of_nonneg_right this (exp_pos _).le
      _ = _ := by unfold w; ring
  have size : (2*(L:ℝ)+1)^2 ≤ 100*((n:ℝ)+1) := by nlinarith
  have s0 : 0 ≤ S := sum_nonneg fun B _ => ind_nonneg _ _ _
  have pp : (0:ℝ) ≤ p n := Nat.cast_nonneg _
  have key : c ≤ p n * (100*((n:ℝ)+1)*w) * ((n:ℝ)+1)^4096 := by
    rw [div_le_iff₀ (by positivity)] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ pp) (by positivity))
    exact zw.trans (mul_le_mul_of_nonneg_right size w0.le)
  rw [pow_succ]
  exact chain hc pp (by positivity) (by positivity) (Nat.cast_nonneg _) lower key

/-- A sum over the beads minus its mean under the independent law. -/
def dev (n L : ℕ) (a : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  ∑ i ∈ B, a i - ∑ i ∈ range (2*n), occ n L i * a i

theorem dev_neg (a : ℕ → ℝ) (B : Finset ℕ) : dev n L (fun i => -a i) B = -dev n L a B := by
  simp [dev]; ring

theorem point_mgf {q u : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hu : |u| ≤ 1) :
    q * exp (u*(1-q)) + (1-q) * exp (-(u*q)) ≤ exp (u^2*(q*(1-q))) := by
  have b (x : ℝ) (hx : |x| ≤ 1) : exp x ≤ 1 + x + x^2 := by
    have := Real.abs_exp_sub_one_sub_id_le hx
    linarith [(abs_le.mp this).2]
  have a1 : |u*(1-q)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-q)]
    nlinarith [abs_nonneg u]
  have a2 : |-(u*q)| ≤ 1 := by
    rw [abs_neg,abs_mul,abs_of_nonneg h0]
    nlinarith [abs_nonneg u]
  have c1 := mul_le_mul_of_nonneg_left (b _ a1) h0
  have c2 := mul_le_mul_of_nonneg_left (b _ a2) (by linarith : 0 ≤ 1-q)
  have d := Real.add_one_le_exp (u^2*(q*(1-q)))
  nlinarith

theorem dev_mgf (n L : ℕ) (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 1) (θ : ℝ) (h : |θ| ≤ 1) :
    ∑ B ∈ (range (2*n)).powerset, ind n L B * exp (θ*dev n L a B) ≤
      exp (θ^2 * ∑ i ∈ range (2*n), occ n L i*(1-occ n L i)) := by
  have e (B : Finset ℕ) (hB : B ∈ (range (2*n)).powerset) : exp (θ*dev n L a B) =
      (∏ i ∈ B, exp (θ*a i*(1-occ n L i))) *
        ∏ i ∈ range (2*n) \ B, exp (-(θ*a i*occ n L i)) := by
    rw [← exp_sum,← exp_sum,← exp_add]
    congr 1
    unfold dev
    rw [← sum_sdiff (mem_powerset.mp hB) (f:=fun i => occ n L i*a i),mul_sub,mul_add,mul_sum,
      mul_sum,mul_sum]
    have : ∑ i ∈ B, θ*a i*(1-occ n L i) = ∑ i ∈ B, θ*a i - ∑ i ∈ B, θ*(occ n L i*a i) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this,sum_neg_distrib,sum_congr rfl fun i (_ : i ∈ range (2*n) \ B) =>
      show θ*(occ n L i*a i) = θ*a i*occ n L i by ring]
    ring
  rw [sum_congr rfl fun B hB => by rw [e B hB],ind_mean,mul_sum,exp_sum]
  refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · have := (occ_pos n L i).le
    have := sub_nonneg.mpr (occ_lt n L i).le
    positivity
  · have hu : |θ*a i| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ h (abs_nonneg _) (ha i)
    refine (point_mgf (occ_pos n L i).le (occ_lt n L i).le hu).trans (exp_le_exp.mpr ?_)
    have q : 0 ≤ occ n L i*(1-occ n L i) :=
      mul_nonneg (occ_pos n L i).le (sub_nonneg.mpr (occ_lt n L i).le)
    refine mul_le_mul_of_nonneg_right ?_ q
    rw [mul_pow]
    have : a i^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ha i)
    nlinarith [sq_nonneg θ]

end SignLaws.Long
