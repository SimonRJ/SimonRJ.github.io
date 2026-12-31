import SignLaws.WreathClasses
import FixedPointLimit

/-!
# The growth of coloured partition counts

A nondecreasing sequence that satisfies Euler's convolution with the factor `c`, as the numbers
of partitions in `c` colours do, has the same local law as the partition numbers, with the
constant multiplied by the square root of `c`. The proof follows the case of one colour.
-/
noncomputable section
open Filter Topology Real Finset
namespace SignLaws.Growth
open OPAC038 OPAC038.Limit OPAC038.Moment

/-- The sum of the first terms of a sequence. -/
def acc (q : ℕ → ℕ) (j : ℕ) := q j + total j (fun i => q (j-i))
/-- The first moment. -/
def mom (q : ℕ → ℕ) (n : ℕ) := total n (fun j => j * q (n-j))

theorem acc_step (q : ℕ → ℕ) (j : ℕ) : acc q (j+1) = q (j+1) + acc q j := by
  unfold acc
  rw [total_shift]
  simp [Nat.add_sub_add_right]

theorem mom_step (q : ℕ → ℕ) (j : ℕ) : mom q (j+1) = mom q j + acc q j := by
  unfold mom acc
  rw [total_shift]
  simp only [Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.one_mul, Nat.add_mul]
  rw [total_add]
  omega

/-- What is used of the numbers of partitions in `c` colours. -/
structure Law (c : ℕ) (q : ℕ → ℕ) : Prop where
  pos : 0 < c
  start : 0 < q 0
  mono : Monotone q
  euler : ∀ n, n * q n = c * total n (fun j => sigma j * q (n-j))
  small : Tendsto (fun n => (q n:ℝ) / (acc q n:ℝ)) atTop (𝓝 0)

variable {c : ℕ} {q : ℕ → ℕ}

theorem Law.positive (h : Law c q) (n : ℕ) : 0 < q n := h.start.trans_le (h.mono (Nat.zero_le n))

theorem sigma_ge {j : ℕ} (hj : 0 < j) : j ≤ sigma j := by
  obtain ⟨j,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
  unfold sigma
  rw [total,Nat.mod_self,if_pos rfl]
  exact Nat.le_add_left _ _

theorem total_le {f g : ℕ → ℕ} (n : ℕ) (h : ∀ i, 0 < i → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [total,total]; exact add_le_add ih (h _ n.succ_pos)

theorem Law.mom_le (h : Law c q) (n : ℕ) : mom q n ≤ n * q n := by
  rw [h.euler]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ h.pos)
  exact total_le n fun i hi => Nat.mul_le_mul_right _ (sigma_ge hi)

theorem cutoff (h : Law c q) (n k : ℕ) : k * acc q n ≤ k * (k+1) * q n + mom q n := by
  have aux (m : ℕ) :
      k * total m (fun j => q (n-j)) ≤
      k * min m k * q n + total m (fun j => j * q (n-j)) := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total,total,mul_add]
      by_cases hk : m+1 ≤ k
      · rw [min_eq_left (show m ≤ k by omega)] at ih
        rw [min_eq_left hk,mul_add k m 1,mul_one,add_mul]
        have step := Nat.mul_le_mul_left k (h.mono (Nat.sub_le n (m+1)))
        omega
      · rw [min_eq_right (show k ≤ m by omega)] at ih
        rw [min_eq_right (show k ≤ m+1 by omega)]
        have step := Nat.mul_le_mul_right (q (n-(m+1))) (show k ≤ m+1 by omega)
        omega
  have e := aux n
  have b := Nat.mul_le_mul_right (q n) (Nat.mul_le_mul_left k (min_le_right n k))
  rw [acc,mom,mul_add,mul_add k k 1,mul_one,add_mul]
  omega

theorem Law.acc_small (h : Law c q) :
    Tendsto (fun n : ℕ => (acc q n:ℝ) / ((n:ℝ) * q n)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n => hx.trans_le (by positivity))
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have pos : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk' : 2 < ε * k := by rwa [div_lt_iff₀ he,mul_comm] at hk
  filter_upwards [eventually_ge_atTop (k*(k+1)),eventually_gt_atTop 0] with n hn hz
  have bn : 0 < (n:ℝ)*q n := mul_pos (by exact_mod_cast hz) (by exact_mod_cast h.positive n)
  have m : (k:ℝ) * acc q n ≤ 2 * (n * q n) := by
    have a := cutoff h n k
    have b := h.mom_le n
    have t := Nat.mul_le_mul_right (q n) hn
    exact_mod_cast (show k * acc q n ≤ 2*(n*q n) by omega)
  rw [div_lt_iff₀ bn]
  apply lt_of_mul_lt_mul_left _ pos.le
  exact m.trans_lt (by nlinarith [mul_lt_mul_of_pos_right hk' bn])

theorem Law.abel_eventually (h : Law c q) (f g : ℕ → ℕ) (a b : ℝ)
    (he : ∀ᶠ m in atTop, a * (total m f : ℝ) ≤ b * (total m g : ℝ))
    {ε : ℝ} (heps : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a * (total n (fun j => f j * q (n-j)) : ℝ) <
      b * (total n (fun j => g j * q (n-j)) : ℝ) + ε * ((n:ℝ) * q n) := by
  obtain ⟨C,hC⟩ := prefix_cap _ _ he
  have ev : ∀ᶠ n : ℕ in atTop, C/ε < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [ev,eventually_ge_atTop 3] with n hn h3
  have hp : 0 < (q n : ℝ) := by
    exact_mod_cast h.positive n
  have h' := abel_real f g (fun i => q (n-i)) a b C hC
    (fun i => h.mono (by omega)) n
  refine h'.trans_lt (add_lt_add_of_le_of_lt le_rfl ?_)
  rw [← mul_assoc ε, mul_comm ε]
  exact mul_lt_mul_of_pos_right ((div_lt_iff₀ heps).mp hn) hp

theorem Law.moment_ratio (h : Law c q) :
    Tendsto (fun n : ℕ => (mom q n:ℝ) / ((n:ℝ) * q n)) atTop (𝓝 ((c * alpha ^ 2)⁻¹)) := by
  have hd := divisor_limit
  have cc : (0:ℝ) < c := by exact_mod_cast h.pos
  have pa : 0 < c * alpha ^ 2 := by have := alpha_pos; positivity
  have pn (n : ℕ) (h0 : 0 < n) : 0 < (n:ℝ) * q n :=
    mul_pos (by exact_mod_cast h0) (by exact_mod_cast h.positive n)
  have eu (n : ℕ) : (c:ℝ) * (total n (fun j => sigma j * q (n-j)) : ℕ) = n * q n := by
    exact_mod_cast (h.euler n).symm
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨d,xd,da⟩ := exists_between hx
    have cp : d * c * alpha ^ 2 < 1 := by
      rw [← one_div] at da
      rw [mul_assoc]
      exact (lt_div_iff₀ pa).mp da
    have he : ∀ᶠ m : ℕ in atTop, d*c * (total m sigma : ℝ) ≤ 1 * (tri m : ℝ) := by
      filter_upwards [(hd.const_mul (d*c)).eventually (gt_mem_nhds cp),
        eventually_gt_atTop 0] with m hm hm0
      change d*c * ((total m sigma : ℝ) / tri m) < 1 at hm
      rw [← mul_div_assoc] at hm
      exact ((div_lt_iff₀ (tri_positive m hm0)).mp hm).le
    have e := h.abel_eventually sigma (fun j => j) (d*c) 1 he (sub_pos.mpr xd)
    filter_upwards [e,eventually_gt_atTop 0] with n t h0
    rw [mul_assoc d,eu,one_mul] at t
    rw [lt_div_iff₀ (pn n h0)]
    unfold mom
    linarith only [t]
  · intro x hx
    obtain ⟨d,ad,dx⟩ := exists_between hx
    have cp : 1 < d * c * alpha ^ 2 := by
      rw [← one_div] at ad
      rw [mul_assoc]
      exact (div_lt_iff₀ pa).mp ad
    have he : ∀ᶠ m : ℕ in atTop, 1 * (tri m : ℝ) ≤ d*c * (total m sigma : ℝ) := by
      filter_upwards [(hd.const_mul (d*c)).eventually (lt_mem_nhds cp),
        eventually_gt_atTop 0] with m hm hm0
      change 1 < d*c * ((total m sigma : ℝ) / tri m) at hm
      rw [← mul_div_assoc] at hm
      exact ((lt_div_iff₀ (tri_positive m hm0)).mp hm).le
    have e := h.abel_eventually (fun j => j) sigma 1 (d*c) he (sub_pos.mpr dx)
    filter_upwards [e,eventually_gt_atTop 0] with n t h0
    rw [mul_assoc d,eu,one_mul] at t
    rw [div_lt_iff₀ (pn n h0)]
    unfold mom
    linarith only [t]

section Slope
variable (q)
def countP (n : ℕ) : ℝ := q n
def cumP (n : ℕ) : ℝ := acc q n
def firstP (n : ℕ) : ℝ := mom q n
def topP (n : ℕ) := (firstP q n + cumP q n)^2
def baseP (n : ℕ) := (n:ℝ) * cumP q n ^ 2

variable {q}

theorem Law.one_p (h : Law c q) (n : ℕ) : 1 ≤ countP q n := by
  unfold countP; exact_mod_cast h.positive n

theorem Law.one_cum (h : Law c q) (n : ℕ) : 1 ≤ cumP q n := by
  apply (h.one_p n).trans
  unfold countP cumP acc
  exact_mod_cast Nat.le_add_right _ _

variable (q)
theorem cum_add (n : ℕ) : cumP q (n+1) = cumP q n + countP q (n+1) := by
  simp [cumP,countP,acc_step,add_comm]

theorem first_add (n : ℕ) : firstP q (n+1) = firstP q n + cumP q n := by
  simp [firstP,cumP,mom_step]

variable {q} in
theorem Law.base_inc (h : Law c q) (n : ℕ) : baseP q n < baseP q (n+1) := by
  have hp := h.one_p (n+1)
  have h2 := h.one_cum n
  have a : cumP q n ^ 2 ≤ cumP q (n+1) ^ 2 := by rw [cum_add q]; nlinarith
  unfold baseP
  push_cast
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : (n:ℝ)<n+1)
    (pow_pos (by linarith : 0 < cumP q n) 2)) (by gcongr)

variable {q} in
theorem Law.base_grow (h : Law c q) : Tendsto (baseP q) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (h.one_cum n))

def rate (n : ℕ) :=
  (2*(firstP q n / (n * countP q n)) + cumP q n / (n * countP q n)) /
    (2 - countP q n / cumP q n + cumP q n / (n * countP q n)*(1-countP q n / cumP q n)^2)

variable {q} in
theorem Law.rate_eq (h : Law c q) (n : ℕ) :
    (topP q (n+1) - topP q n) / (baseP q (n+1) - baseP q n) = rate q (n+1) := by
  have pc : 0 < cumP q (n+1) := lt_of_lt_of_le zero_lt_one (h.one_cum _)
  have pp : 0 < countP q (n+1) := lt_of_lt_of_le zero_lt_one (h.one_p _)
  have pn : 0 < ((n+1 : ℕ):ℝ) := by positivity
  have u : topP q (n+1) - topP q n =
      ((n+1:ℕ):ℝ) * countP q (n+1)*cumP q (n+1) *
      (2*(firstP q (n+1) / (((n+1:ℕ):ℝ)*countP q (n+1))) +
       cumP q (n+1) / (((n+1:ℕ):ℝ)*countP q (n+1))) := by
    unfold topP
    rw [← first_add q n]
    field_simp
    ring
  have v : baseP q (n+1) - baseP q n =
      ((n+1:ℕ):ℝ) * countP q (n+1)*cumP q (n+1) *
      (2-countP q (n+1)/cumP q (n+1) + cumP q (n+1)/(((n+1:ℕ):ℝ)*countP q (n+1)) *
        (1-countP q (n+1)/cumP q (n+1))^2) := by
    unfold baseP
    rw [show cumP q n = cumP q (n+1) - countP q (n+1) by rw [cum_add q]; ring]
    field_simp

    ring
  rw [u,v,mul_div_mul_left _ _ (by positivity : ((n+1:ℕ):ℝ)*countP q (n+1)*cumP q (n+1) ≠ 0)]
  rfl

end Slope

theorem Law.cum_law (h : Law c q) :
    Tendsto (fun n : ℕ => √(n:ℝ) * (q n:ℝ) / (acc q n:ℝ)) atTop (𝓝 (√c * alpha)) := by
  have u := h.moment_ratio
  let L := (c*alpha^2)⁻¹
  have a2 : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have a1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ra : Tendsto (rate q) atTop (𝓝 L) := by
    have h' := ((a2.mul u).add h.acc_small).div
      ((a2.sub h.small).add (h.acc_small.mul ((a1.sub h.small).pow 2)))
      (by norm_num)
    have eq : ((2:ℝ)*L+0)/(2-0+0*(1-0)^2) = L := by ring
    rw [← eq]
    exact h'
  have along : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have main : Tendsto (fun n => topP q n / baseP q n) atTop (𝓝 L) := by
    apply slope_ratio _ _ _ h.base_inc h.base_grow
    simp_rw [h.rate_eq]
    exact ra.comp along
  have sq : Tendsto (fun n : ℕ => (firstP q n + cumP q n)/(√(n:ℝ)*cumP q n))
      atTop (𝓝 (√L)) := by
    apply main.sqrt.congr'
    filter_upwards with n
    have nn : 0 ≤ firstP q n := Nat.cast_nonneg _
    have nc : 0 ≤ cumP q n := Nat.cast_nonneg _
    simp only [Function.comp_def,topP,baseP]
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (add_nonneg nn nc),
        Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq nc]
  have d : Tendsto (fun n : ℕ => (firstP q n+cumP q n)/((n:ℝ)*countP q n)) atTop (𝓝 L) := by
    simpa only [add_zero,← add_div] using u.add h.acc_small
  have ha := alpha_pos
  have hc : (0:ℝ) < c := by exact_mod_cast h.pos
  have lp : 0 < L := by unfold L;positivity
  have eq : √L/L = √c*alpha := by
    unfold L
    rw [Real.sqrt_inv,Real.sqrt_mul hc.le,Real.sqrt_sq ha.le]
    have e := Real.sq_sqrt hc.le
    have := Real.sqrt_pos.mpr hc
    field_simp
    rw [← e]
    simp only [Real.sqrt_sq this.le]
    ring
  rw [← eq]
  apply (sq.div d lp.ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nn : 0 ≤ firstP q n := Nat.cast_nonneg _
  have nc : 0 < cumP q n := lt_of_lt_of_le zero_lt_one (h.one_cum n)
  have np : 0 < countP q n := lt_of_lt_of_le zero_lt_one (h.one_p n)
  have ns : 0 < (n:ℝ) := by exact_mod_cast hn
  have sumpos : 0 < firstP q n + cumP q n := by linarith
  change (firstP q n+cumP q n)/(√(n:ℝ)*cumP q n)/((firstP q n+cumP q n)/(n*countP q n)) =
    √(n:ℝ)*countP q n/cumP q n
  field_simp
  calc
    _ = (√(n:ℝ))^2 * countP q n * cumP q n * (firstP q n + cumP q n) := by rw [Real.sq_sqrt ns.le];ring
    _ = _ := by ring


theorem Law.pp (h : Law c q) (n : ℕ) : 0 < (q n:ℝ) := by exact_mod_cast h.positive n
theorem Law.pacc (h : Law c q) (n : ℕ) : 0 < (acc q n:ℝ) := by
  exact_mod_cast (h.positive n).trans_le (Nat.le_add_right _ _)

def step (q : ℕ → ℕ) (n : ℕ) : ℝ := log (acc q n:ℝ) - log (acc q (n-1):ℝ)
def slope (q : ℕ → ℕ) (n : ℕ) : ℝ := √(n:ℝ) * step q n

theorem acc_step_real {n : ℕ} (hn : 0 < n) : (acc q n:ℝ) = q n + (acc q (n-1):ℝ) := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.succ_sub_one,acc_step,Nat.cast_add]

theorem Law.step_bounds (h : Law c q) {n : ℕ} (hn : 0 < n) :
    (q n:ℝ) / (acc q n:ℝ) ≤ step q n ∧ step q n ≤ (q n:ℝ) / (acc q (n-1):ℝ) := by
  have a := h.pacc n
  have b := h.pacc (n-1)
  have l := log_le_sub_one_of_pos (div_pos b a)
  have u := log_le_sub_one_of_pos (div_pos a b)
  rw [log_div b.ne' a.ne'] at l
  rw [log_div a.ne' b.ne'] at u
  have e : (q n:ℝ) = (acc q n:ℝ) - (acc q (n-1):ℝ) := by linarith only [acc_step_real (q:=q) hn]
  rw [step,e,sub_div,sub_div,div_self a.ne',div_self b.ne']
  exact ⟨by linarith only [l],u⟩

theorem Law.slope_limit (h : Law c q) : Tendsto (slope q) atTop (𝓝 (√c*alpha)) := by
  have lw := h.cum_law
  have hb : 0 < √c*alpha := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast h.pos)) alpha_pos
  have zero : Tendsto (fun n => (q n:ℝ) / acc q n) atTop (𝓝 0) := by
    apply (lw.div_atTop grow_sqrt).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a := h.pacc n
    have b : 0 < √(n:ℝ) := by positivity
    field_simp
    ring
  have t : Tendsto (fun n => (acc q (n-1):ℝ)/acc q n) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x:=(1:ℝ))).sub zero
    rw [sub_zero] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a := h.pacc n
    rw [← div_self a.ne',← sub_div]
    congr 1
    linarith only [acc_step_real (q:=q) hn]
  have hi := lw.div t one_ne_zero
  rw [div_one] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lw hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [slope,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.step_bounds hn).1 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply,div_div_div_cancel_right₀ (h.pacc n).ne',slope,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h.step_bounds hn).2 (by positivity)

theorem Law.slope_nonneg (h : Law c q) (n : ℕ) : 0 ≤ slope q n := by
  by_cases hn : 0 < n
  · exact mul_nonneg (by positivity) ((div_pos (h.pp n) (h.pacc n)).le.trans
      (h.step_bounds hn).1)
  · simp [slope,show n=0 by omega]

/-- Extreme slopes on [n−j,n]. The proof uses a telescoping sum with
    j terms. Endpoints are selected for each n before passing to a limit. -/
theorem Law.extreme_slopes (h : Law c q) (n j : ℕ) :
    ∃ l u : ℕ, n-j ≤ l ∧ n-j ≤ u ∧ (j < n →
      (j:ℝ) / √(n:ℝ) * slope q l ≤ log (acc q n:ℝ) - log (acc q (n-j):ℝ) ∧
      log (acc q n:ℝ) - log (acc q (n-j):ℝ) ≤ (j:ℝ) / √((n-j:ℕ):ℝ) * slope q u) := by
  let I := Finset.Icc (n-j) n
  have hm : I.Nonempty := ⟨n,Finset.mem_Icc.mpr ⟨Nat.sub_le _ _,le_rfl⟩⟩
  obtain ⟨l,hl,bl⟩ := Finset.exists_min_image I (slope q) hm
  obtain ⟨u,hu,bu⟩ := Finset.exists_max_image I (slope q) hm
  refine ⟨l,u,(mem_Icc.mp hl).1,(mem_Icc.mp hu).1,?_⟩
  intro hj
  have p : 0 < ((n-j:ℕ):ℝ) := by exact_mod_cast (show 0<n-j by omega)
  have r := Real.sqrt_pos_of_pos p
  let f := fun i : ℕ => log (acc q (n-j+i):ℝ)
  have single (i : ℕ) (hi : i ∈ Finset.range j) :
      slope q l / √(n:ℝ) ≤ f (i+1)-f i ∧
      f (i+1)-f i ≤ slope q u / √((n-j:ℕ):ℝ) := by
    let k := n-j+i+1
    have iv := mem_range.mp hi
    have band : k ∈ I := mem_Icc.mpr (by unfold k; omega)
    have kp : 0 < (k:ℝ) := by positivity
    have eq : f (i+1)-f i = slope q k / √(k:ℝ) := by
      rw [slope,mul_div_cancel_left₀ _ (Real.sqrt_pos_of_pos kp).ne']
      unfold step k f
      rw [Nat.add_sub_cancel_right,Nat.add_assoc]
    rw [eq]
    exact ⟨div_le_div₀ (h.slope_nonneg k) (bl k band) (Real.sqrt_pos_of_pos kp)
      (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp band).2)),
      div_le_div₀ (h.slope_nonneg u) (bu k band) r
      (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp band).1))⟩
  have lo := sum_le_sum fun i hi => (single i hi).1
  have up := sum_le_sum fun i hi => (single i hi).2
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul] at lo up
  have eq : f j - f 0 = log (acc q n:ℝ)-log (acc q (n-j):ℝ) := by
    unfold f
    rw [Nat.sub_add_cancel hj.le,Nat.add_zero]
  rw [eq] at lo up
  constructor
  · convert lo using 1
    ring
  · convert up using 1
    ring

theorem Law.acc_ratio (h : Law c q) {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun n => (j n:ℝ)/√n) atTop (𝓝 x)) :
    Tendsto (fun n => (acc q (n-j n):ℝ) / acc q n) atTop (𝓝 (exp (-(√c*alpha*x)))) := by
  obtain ⟨a,c',top⟩ := shift_growth hj
  choose l u hl hu hw using fun n => h.extreme_slopes n (j n)
  have tl := h.slope_limit.comp (tendsto_atTop_mono hl top)
  have tu := h.slope_limit.comp (tendsto_atTop_mono hu top)
  have asq := a.sqrt
  rw [Real.sqrt_one] at asq
  have up : Tendsto (fun n => (j n:ℝ)/√((n-j n:ℕ):ℝ)) atTop (𝓝 x) := by
    have z := hj.div asq one_ne_zero
    rw [div_one] at z
    apply z.congr'
    filter_upwards [c'] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [Pi.div_apply,Real.sqrt_div (by positivity),div_div_div_cancel_right₀ (Real.sqrt_pos_of_pos hp).ne']
  have logs : Tendsto (fun n => log (acc q n:ℝ) - log (acc q (n-j n):ℝ)) atTop (𝓝 (x*(√c*alpha))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hj.mul tl) (up.mul tu)
      (c'.mono fun n hn => (hw n hn).1) (c'.mono fun n hn => (hw n hn).2)
  rw [mul_comm (√c*alpha) x]
  apply logs.neg.rexp.congr'
  filter_upwards with n
  rw [neg_sub,exp_sub,exp_log (h.pacc _),exp_log (h.pacc _)]

/-- The singleton tail ratio from one local estimate for the discrete
    primitive, without a Hardy–Ramanujan hypothesis. -/
theorem Law.ratio (h : Law c q) {j : ℕ → ℕ} {x : ℝ}
    (hj : Tendsto (fun n => (j n:ℝ)/√n) atTop (𝓝 x)) :
    Tendsto (fun n => (q (n-j n):ℝ) / q n) atTop (𝓝 (exp (-(√c*alpha*x)))) := by
  obtain ⟨a,c',top⟩ := shift_growth hj
  have mass := h.acc_ratio hj
  have lw := h.cum_law
  have hb : 0 < √c*alpha := mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast h.pos)) alpha_pos
  have v := (lw.comp top).div lw hb.ne'
  have r := a.sqrt
  rw [Real.sqrt_one] at r
  rw [div_self hb.ne'] at v
  have t := (v.div r one_ne_zero).mul mass
  rw [div_one,one_mul] at t
  apply t.congr'
  filter_upwards [c'] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have mp : 0 < ((n-j n:ℕ):ℝ) := by exact_mod_cast (show 0<n-j n by omega)
  have a' := h.pacc n
  have b' := h.pacc (n-j n)
  have p' := h.pp n
  simp only [Pi.div_apply,Function.comp_apply,Real.sqrt_div mp.le]
  field_simp
  ring

end SignLaws.Growth
