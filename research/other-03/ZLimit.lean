import ZAvoid
noncomputable section
namespace Hopkins.Zeros
open OPAC038 OPAC038.Singletons OPAC038.Limit Filter Topology Real

def cut (n : ℕ) := ⌈4*√(n:ℝ)⌉₊

theorem cut_ge (n : ℕ) : 4*n.sqrt ≤ cut n := by
  have h : (n.sqrt:ℝ) ≤ √(n:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  have h' := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans (Nat.le_ceil _)
  exact_mod_cast h'

theorem cut_lim (m : ℕ) :
    Tendsto (fun n => ((cut n+m+1:ℕ):ℝ)/√(n:ℝ)) atTop (𝓝 4) := by
  have h : Tendsto (fun n : ℕ => (4:ℝ)+((m:ℝ)+2)/√(n:ℝ)) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).add
      ((tendsto_const_nhds (x:=((m:ℝ)+2))).div_atTop grow_sqrt)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    apply (le_div_iff₀ (by positivity : 0 < √(n:ℝ))).mpr
    unfold cut
    push_cast
    linarith [Nat.le_ceil (4*√(n:ℝ)), Nat.cast_nonneg (α:=ℝ) m]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hs : 0 < √(n:ℝ) := by positivity
    rw [div_le_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne']
    unfold cut
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4*√(n:ℝ))]

def ratio := 1-exp (-(alpha*4))

theorem avoid_lim (m : ℕ) {d : ℕ → ℕ} {x : ℝ}
    (hd : Tendsto (fun n => (d n:ℝ)/√(n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => ((avoidSet (n-d n) (cut n) m).card:ℝ)/p n)
      atTop (𝓝 (exp (-(alpha*x))*ratio^m)) := by
  induction m generalizing d x with
  | zero => simpa [omit_base] using partition_ratio hd
  | succ m ih =>
    let e := fun n => d n + (cut n + m + 1)
    have he : Tendsto (fun n => (e n:ℝ)/√(n:ℝ)) atTop (𝓝 (x+4)) := by
      simpa [e,add_div] using hd.add (cut_lim m)
    have h := (ih hd).sub (ih he)
    rw [show exp (-(alpha*x))*ratio^(m+1) =
        exp (-(alpha*x))*ratio^m - exp (-(alpha*(x+4)))*ratio^m by
      rw [mul_add,neg_add,exp_add,pow_succ]; unfold ratio; ring]
    apply h.congr'
    filter_upwards [(shift_growth he).2.1] with n hn
    dsimp [e] at hn ⊢
    rw [← Nat.sub_sub,←sub_div]
    have heq := omit_rec (n:=n-d n) (a:=cut n) (m:=m) (by omega)
    rw [←heq,Nat.cast_add,add_sub_cancel_right]

theorem avoid_zero (m : ℕ) :
    Tendsto (fun n => ((avoidSet n (cut n) m).card:ℝ)/p n)
      atTop (𝓝 (ratio^m)) := by
  simpa using avoid_lim m (d:=fun _ => 0) (x:=0) (by simp)

#print axioms avoid_zero
