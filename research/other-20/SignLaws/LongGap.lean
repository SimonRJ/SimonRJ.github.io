import SignLaws.LongDev

/-!
# The mean weight grows towards the ends

The mean logarithmic weight of a hook of length `k` depends only on the end that lies further
from the middle, and it grows there at the rate `k/a` at the distance `a`.
-/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace SignLaws.Long

/-- The decrease of the occupation at the distance `v`. -/
def om (L : ℕ) (v : ℝ) : ℝ := sinh (1/(2*L)) / (cosh (v/L) + cosh (1/(2*L)))

theorem om_eq (L : ℕ) (v : ℝ) (hL : 0 < L) :
    1/(1+exp ((v-1/2)/L)) - 1/(1+exp ((v+1/2)/L)) = om L v := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  unfold om
  have e1 : (v-1/2)/L = v/L - 1/(2*L) := by field_simp; ring
  have e2 : (v+1/2)/L = v/L + 1/(2*L) := by field_simp; ring
  rw [e1,e2,sinh_eq,cosh_eq,cosh_eq,sub_eq_add_neg (v/L),exp_add,exp_add,exp_neg,exp_neg]
  generalize hx : exp (v/L) = x
  generalize hy : exp (1/(2*(L:ℝ))) = y
  have x0 : 0 < x := hx ▸ exp_pos _
  have y0 : 0 < y := hy ▸ exp_pos _
  field_simp
  ring

theorem om_pos {L : ℕ} (hL : 0 < L) (v : ℝ) : 0 < om L v := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  unfold om
  have := cosh_pos (v/L)
  have := cosh_pos (1/(2*(L:ℝ)))
  have : 0 < sinh (1/(2*(L:ℝ))) := sinh_pos_iff.mpr (by positivity)
  positivity

theorem om_even (L : ℕ) (v : ℝ) : om L (-v) = om L v := by
  unfold om; rw [neg_div,cosh_neg]

theorem om_anti {L : ℕ} (hL : 0 < L) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) : om L v ≤ om L u := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  unfold om
  have a : cosh (u/L) ≤ cosh (v/L) := by
    rw [cosh_le_cosh,abs_of_nonneg (by positivity),abs_of_nonneg (by have := hu.trans h; positivity)]
    gcongr
  have := cosh_pos (u/L)
  have := cosh_pos (1/(2*(L:ℝ)))
  have : 0 < sinh (1/(2*(L:ℝ))) := sinh_pos_iff.mpr (by positivity)
  gcongr

/-- The potential difference. The sum runs over `|v| < M`. -/
def G (L M : ℕ) (u : ℤ) : ℝ := ∑ v ∈ Ioo (-(M:ℤ)) M, om L v * log ((u:ℝ)-v)

theorem G_even (L M : ℕ) (u : ℤ) : G L M (-u) = G L M u := by
  unfold G
  refine sum_nbij' (fun v => -v) (fun v => -v) ?_ ?_ ?_ ?_ ?_
  · intro v hv; beta_reduce; rw [mem_Ioo] at *; constructor <;> omega
  · intro v hv; beta_reduce; rw [mem_Ioo] at *; constructor <;> omega
  · intro v _; ring
  · intro v _; ring
  · intro v _
    push_cast
    rw [om_even,← log_neg_eq_log ((u:ℝ) - -v)]
    congr 2; ring

/-- The sum over a box. -/
def box (m : ℕ) (u : ℤ) : ℝ := ∑ v ∈ Ioo (-(m:ℤ)) m, log ((u:ℝ)-v)

theorem Ioo_succ (m : ℕ) (hm : 0 < m) (f : ℤ → ℝ) :
    ∑ v ∈ Ioo (-((m+1:ℕ):ℤ)) ((m+1:ℕ):ℤ), f v = ∑ v ∈ Ioo (-(m:ℤ)) m, f v + (f m + f (-m)) := by
  have : Ioo (-((m+1:ℕ):ℤ)) ((m+1:ℕ):ℤ) = insert (m:ℤ) (insert (-(m:ℤ)) (Ioo (-(m:ℤ)) m)) := by
    ext v; simp only [mem_insert,mem_Ioo]; omega
  rw [this,sum_insert (by simp only [mem_insert,mem_Ioo]; omega),
    sum_insert (by simp only [mem_Ioo]; omega)]
  ring

theorem box_step {m : ℕ} (hm : 0 < m) (u : ℤ) :
    box m (u+1) - box m u = log ((u:ℝ)+m) - log ((u:ℝ)-m+1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have : Ioo (-((0+1:ℕ):ℤ)) ((0+1:ℕ):ℤ) = {0} := by ext v; simp only [mem_Ioo,mem_singleton]; omega
    unfold box
    rw [this,sum_singleton,sum_singleton]
    push_cast; congr 2 <;> ring
  | succ m hm ih =>
    unfold box at ih ⊢
    rw [Ioo_succ m hm,Ioo_succ m hm]
    push_cast at ih ⊢
    have e1 : (u:ℝ)+1-(-(m:ℝ)) = u+(m+1) := by ring
    have e2 : (u:ℝ)-(-(m:ℝ)) = u+m := by ring
    have e3 : (u:ℝ)-(m+1)+1 = u-m := by ring
    have e4 : (u:ℝ)+1-m = u-m+1 := by ring
    rw [e1,e2,e3,e4]
    linarith

/-- `G` is a positive combination of box sums. -/
theorem G_boxes (L M : ℕ) (hM : 0 < M) (u : ℤ) :
    G L M u = ∑ m ∈ Ico 1 M, (om L ((m:ℝ)-1) - om L m)*box m u + om L ((M:ℝ)-1)*box M u := by
  induction M, hM using Nat.le_induction with
  | base =>
    have : Ioo (-((0+1:ℕ):ℤ)) ((0+1:ℕ):ℤ) = {0} := by ext v; simp only [mem_Ioo,mem_singleton]; omega
    unfold G box
    rw [this]; simp
  | succ M hM ih =>
    have a : box (M+1) u = box M u + (log ((u:ℝ)-(M:ℤ)) + log ((u:ℝ)-(-(M:ℤ):ℤ))) :=
      Ioo_succ M hM _
    have b : G L (M+1) u = G L M u + (om L (M:ℤ)*log ((u:ℝ)-(M:ℤ)) +
        om L (-(M:ℤ):ℤ)*log ((u:ℝ)-(-(M:ℤ):ℤ))) := Ioo_succ M hM _
    rw [b,sum_Ico_succ_top hM,ih,a]
    push_cast
    rw [om_even]
    ring_nf

theorem box_mono {m : ℕ} (hm : 0 < m) {u : ℤ} (hu : 0 ≤ u) : 0 ≤ box m (u+1) - box m u := by
  rw [box_step hm]
  have m1 : (1:ℤ) ≤ m := by exact_mod_cast hm
  have key : log ((u:ℝ)-m+1) ≤ log ((u:ℝ)+m) := by
    rw [← log_abs]
    have a : |(u:ℝ)-m+1| ≤ u+m := by
      have : |u-m+1| ≤ u+m := by rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    rcases eq_or_lt_of_le (abs_nonneg ((u:ℝ)-m+1)) with h|h
    · rw [← h,log_zero]
      apply log_nonneg
      have : (1:ℤ) ≤ u+m := by omega
      exact_mod_cast this
    · exact log_le_log h a
  linarith

theorem box_gain {m : ℕ} (hm : 0 < m) {u : ℤ} (hu : (m:ℤ) ≤ u) :
    (m:ℝ)/(2*u) ≤ box m (u+1) - box m u := by
  rw [box_step hm]
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have um : (m:ℝ) ≤ u := by exact_mod_cast hu
  have u0 : (0:ℝ) < u := by linarith
  have p : 0 < (u:ℝ)-m+1 := by linarith
  have h := one_sub_inv_le_log_of_pos (show 0 < ((u:ℝ)+m)/((u:ℝ)-m+1) by positivity)
  rw [log_div (by positivity) p.ne'] at h
  refine le_trans ?_ h
  rw [inv_div,one_sub_div (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem tele (f : ℝ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ m ∈ Ico (a+1) (b+1), (f ((m:ℝ)-1) - f m) = f a - f b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top (by omega),ih]
    push_cast
    rw [add_sub_cancel_right]; ring

theorem G_mono {L M : ℕ} (hL : 0 < L) (hM : 0 < M) {u : ℤ} (hu : 0 ≤ u) :
    0 ≤ G L M (u+1) - G L M u := by
  rw [G_boxes L M hM,G_boxes L M hM]
  have a : 0 ≤ ∑ m ∈ Ico 1 M, (om L ((m:ℝ)-1) - om L m)*(box m (u+1) - box m u) := by
    refine sum_nonneg fun m hm => mul_nonneg ?_ (box_mono (mem_Ico.mp hm).1 hu)
    have : (1:ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hm).1
    exact sub_nonneg.mpr (om_anti hL (by linarith) (by linarith))
  have b := mul_nonneg (om_pos hL ((M:ℝ)-1)).le (box_mono hM hu)
  simp_rw [mul_sub] at a b
  rw [sum_sub_distrib] at a
  linarith

/-- The increments of `G` at the distance `u` are at least a constant over `u`. -/
theorem G_gain : ∃ c : ℝ, 0 < c ∧ ∀ L M : ℕ, 0 < L → 2*L < M → ∀ u : ℤ, 2*(L:ℤ) ≤ u →
    c/u ≤ G L M (u+1) - G L M u := by
  have cc : cosh 1 < cosh 2 := by rw [cosh_lt_cosh]; norm_num
  have p1 := cosh_pos (1:ℝ)
  have p2 := cosh_pos (2:ℝ)
  refine ⟨(1/4)*((cosh 2-cosh 1)/((cosh 1+cosh 1)*(cosh 2+cosh 1))),
    by have := sub_pos.mpr cc; positivity,fun L M hL hM u hu => ?_⟩
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have l0 : (0:ℝ) < L := by linarith
  have uL : 2*(L:ℝ) ≤ u := by exact_mod_cast hu
  have u0 : (0:ℝ) < u := by linarith
  have u0' : 0 ≤ u := by omega
  have M0 : 0 < M := by omega
  set K := (cosh 2-cosh 1)/((cosh 1+cosh 1)*(cosh 2+cosh 1)) with hK
  have K0 : 0 < K := by have := sub_pos.mpr cc; positivity
  have drop : 1/(2*(L:ℝ))*K ≤ om L L - om L (2*L:ℕ) := by
    unfold om
    have e1 : (L:ℝ)/L = 1 := div_self l0.ne'
    have e2 : ((2*L:ℕ):ℝ)/L = 2 := by push_cast; field_simp
    rw [e1,e2]
    set b := 1/(2*(L:ℝ))
    have b0 : 0 < b := by positivity
    have b1 : b ≤ 1 := by unfold b; rw [div_le_one (by positivity)]; linarith
    have s1 : b ≤ sinh b := Real.self_le_sinh_iff.mpr b0.le
    have s2 : cosh b ≤ cosh 1 := by
      rw [cosh_le_cosh,abs_of_pos b0,abs_of_pos one_pos]; exact b1
    have s3 := cosh_pos b
    have e : sinh b/(cosh 1+cosh b) - sinh b/(cosh 2+cosh b) =
        sinh b*((cosh 2-cosh 1)/((cosh 1+cosh b)*(cosh 2+cosh b))) := by
      field_simp; ring
    rw [e,hK]
    have := sub_pos.mpr cc
    exact mul_le_mul s1 (by gcongr) (by positivity) (by linarith)
  rw [G_boxes L M M0,G_boxes L M M0]
  have b := mul_nonneg (om_pos hL ((M:ℝ)-1)).le (box_mono M0 u0')
  have pos (m : ℕ) (hm : 1 ≤ m) : 0 ≤ om L ((m:ℝ)-1) - om L m := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact sub_nonneg.mpr (om_anti hL (by linarith) (by linarith))
  have a : (L:ℝ)/(2*u)*(om L L - om L (2*L:ℕ)) ≤
      ∑ m ∈ Ico 1 M, (om L ((m:ℝ)-1) - om L m)*(box m (u+1) - box m u) := by
    rw [← tele (om L) L (2*L) (by omega),mul_sum]
    have sub : Ico (L+1) (2*L+1) ⊆ Ico 1 M := by
      intro m hm; rw [mem_Ico] at *; omega
    refine (sum_le_sum fun m hm => ?_).trans (sum_le_sum_of_subset_of_nonneg sub fun m hm _ =>
      mul_nonneg (pos m (mem_Ico.mp hm).1) (box_mono (mem_Ico.mp hm).1 u0'))
    have hm := mem_Ico.mp hm
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pos m (by omega))
    refine le_trans ?_ (box_gain (by omega) (by omega))
    have : (L:ℝ) ≤ m := by exact_mod_cast (show L ≤ m by omega)
    gcongr
  simp_rw [mul_sub] at a b
  rw [sum_sub_distrib,← mul_sub] at a
  have d := mul_le_mul_of_nonneg_left drop (show 0 ≤ (L:ℝ)/(2*u) by positivity)
  have e : (L:ℝ)/(2*u)*(1/(2*(L:ℝ))*K) = 1/4*K/u := by field_simp; ring
  rw [e] at d
  linarith

/-- The sums over `k` neighbours. -/
def H (L M k : ℕ) (a : ℤ) : ℝ := ∑ j ∈ range k, G L M (a-j)

theorem H_mirror (L M k : ℕ) (a : ℤ) : H L M k (k-1-a) = H L M k a := by
  unfold H
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [← G_even]
  congr 1
  omega

theorem H_step (L M k : ℕ) (a : ℤ) : H L M k (a+1) - H L M k a = G L M (a+1) - G L M (a+1-k) := by
  unfold H
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ]
    push_cast
    rw [show a+1-(k+1:ℤ) = a-k by ring]
    linarith

theorem G_le {L M : ℕ} (hL : 0 < L) (hM : 0 < M) {u v : ℤ} (hu : 0 ≤ u) (h : u ≤ v) :
    G L M u ≤ G L M v := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, v = u+j := ⟨(v-u).toNat,by omega⟩
  clear h
  induction j with
  | zero => simp
  | succ j ih =>
    have := G_mono (L:=L) (M:=M) hL hM (show 0 ≤ u+j by omega)
    push_cast
    rw [← add_assoc]
    linarith

theorem H_mono_step {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (k : ℕ) {a : ℤ} (h : (k:ℤ) ≤ 2*a+2) :
    H L M k a ≤ H L M k (a+1) := by
  have := H_step L M k a
  have : G L M (a+1-k) ≤ G L M (a+1) := by
    rcases le_total 0 (a+1-(k:ℤ)) with c|c
    · exact G_le hL hM c (by omega)
    · rw [← G_even]; exact G_le hL hM (by omega) (by omega)
  linarith

theorem H_mono {L M : ℕ} (hL : 0 < L) (hM : 0 < M) (k : ℕ) {a b : ℤ} (h : (k:ℤ) ≤ 2*a+2)
    (hab : a ≤ b) : H L M k a ≤ H L M k b := by
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, b = a+j := ⟨(b-a).toNat,by omega⟩
  clear hab
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [← add_assoc]
    exact ih.trans (H_mono_step hL hM k (by omega))

/-- The gain over `E` steps near the distance `A`. -/
theorem H_gain : ∃ c : ℝ, 0 < c ∧ ∀ L M k E : ℕ, 0 < L → 2*L < M → ∀ A b : ℤ,
    2*(L:ℤ)+k+E ≤ A → (k:ℤ) ≤ 2*b+2 → b+E ≤ A →
      c*(E*k)/A ≤ H L M k A - H L M k b := by
  obtain ⟨c,hc,g⟩ := G_gain
  refine ⟨c,hc,fun L M k E hL hM A b h1 h2 h3 => ?_⟩
  have M0 : 0 < M := by omega
  have m := H_mono (L:=L) hL M0 k h2 (show b ≤ A-E by omega)
  have A0 : (0:ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have G2 : ∀ (i : ℕ) (u : ℤ), 2*(L:ℤ) ≤ u → u+i ≤ A → c*i/A ≤ G L M (u+i) - G L M u := by
    intro i
    induction i with
    | zero => intro u _ _; simp
    | succ i ih =>
      intro u hu hA
      push_cast at hA ⊢
      have a := ih u hu (by omega)
      have b := g L M hL hM (u+i) (by omega)
      have u0 : (0:ℝ) < ((u+i:ℤ):ℝ) := by exact_mod_cast (show 0 < u+i by omega)
      have : c/A ≤ c/((u+i:ℤ):ℝ) :=
        div_le_div_of_nonneg_left hc.le u0 (by exact_mod_cast (show u+i ≤ A by omega))
      rw [← add_assoc]
      have e : c*((i:ℝ)+1)/A = c*i/A+c/A := by ring
      rw [e]; linarith
  have G3 : ∀ e : ℕ, e ≤ E → c*(e*k)/A ≤ H L M k (A-E+e) - H L M k (A-E) := by
    intro e
    induction e with
    | zero => intro _; simp
    | succ e ih =>
      intro he
      have a := ih (by omega)
      have s := H_step L M k (A-E+e)
      have b := G2 k (A-E+e+1-k) (by omega) (by omega)
      rw [show A-E+e+1-(k:ℤ)+k = A-E+e+1 by ring] at b
      push_cast
      rw [show A-(E:ℤ)+((e:ℤ)+1) = A-E+e+1 by ring]
      have e : c*(((e:ℝ)+1)*k)/A = c*(e*k)/A+c*k/A := by ring
      rw [e]; linarith
  have := G3 E le_rfl
  rw [sub_add_cancel] at this
  linarith

end SignLaws.Long
