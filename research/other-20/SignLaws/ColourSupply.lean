import SignLaws.ColourRegular

/-!
# All estimates of the contour argument for several colours
-/
noncomputable section
open Real Finset Filter Topology
namespace SignLaws.Colours
open OPAC038 OPAC038.Tilt OPAC038.Tilt.ExactDegree OPAC038.Singletons Chord

variable {c n : ℕ}

theorem weight_sum {F : Fin c → ℕ → ℕ} {f : ℕ → ℕ} (h : ∀ k, f k = ∑ i, F i k) (j : ℕ) :
    weight j f = ∑ i, weight j (F i) := by
  induction j with
  | zero => simp [weight,total]
  | succ j ih =>
    have e (g : ℕ → ℕ) : weight (j+1) g = weight j g + (j+1)*g (j+1) := rfl
    simp_rw [e]
    rw [sum_add_distrib,← ih,h,mul_sum]

theorem supply (hc : 0 < c) : Contour.AllRatios.Supply c (Good c) := by
  intro S Sc Ss
  letI := S
  have cr : (0:ℝ) < c := by exact_mod_cast hc
  have mean := mean_top hc
  filter_upwards [paid_sum Sc Ss,mean.eventually prefixes,mean.eventually log_factor,
    mean.eventually angular] with n P pre lf ang
  intro d M eq e wd f _ hf
  have paid := P M e f hf
  obtain ⟨F,hF,sum⟩ := hf
  have sc : (Contour.Tilt.scale d:ℝ) = c*(lengthScale (n/c):ℝ) := by
    rw [show Contour.Tilt.scale d = Contour.AllRatios.colScale c n from eq,
      Contour.AllRatios.colScale,Nat.cast_mul]
  have le : (lengthScale (n/c):ℝ) ≤ (2:ℝ)^(8*d+d/100) := by
    have a : lengthScale (n/c) ≤ 2^(8*d+d/100) := by
      refine (Nat.le_mul_of_pos_left _ hc).trans (le_trans (le_of_eq eq.symm) (S.high d))
    exact_mod_cast a
  have fac := (lf d le).1
  have L0 : (0:ℝ) ≤ lengthScale (n/c) := Nat.cast_nonneg _
  have cap (k : ℕ) : (k:ℝ)*f k ≤ (Contour.Tilt.scale d:ℝ)*(1+Contour.Tilt.factor d) := by
    rw [sum,sc]; push_cast
    rw [mul_sum]
    refine (sum_le_sum fun i _ => (hF i).cap k).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc (c:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ cr.le
    unfold Contour.Tilt.factor
    calc _ = (lengthScale (n/c):ℝ)*(3*Real.log ((n/c:ℕ):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [fac]) L0
  refine ⟨?_,⟨?_,?_,cap,?_,?_,?_⟩,paid⟩
  · rw [sum]
    exact (clean (F ⟨0,hc⟩) (hF _).tests).1.trans
      (single_le_sum (f:=fun i => F i 1) (fun _ _ => Nat.zero_le _) (mem_univ _))
  · rw [show Contour.Tilt.col = c from Sc]; exact wd
  · rw [show Contour.Tilt.col = c from Sc]
    exact ⟨_,eq⟩
  · intro k hk
    refine by_contra fun z => ?_
    have : (1:ℝ) ≤ f k := by exact_mod_cast Nat.pos_of_ne_zero z
    have := (le_mul_of_one_le_right (Nat.cast_nonneg k) this).trans (cap k)
    linarith only [this,hk]
  · intro j _ _
    have m : Contour.Tilt.colMean (Contour.Tilt.scale d) j = partialMean (lengthScale (n/c)) j := by
      unfold Contour.Tilt.colMean partialMean
      refine sum_congr rfl fun k _ => ?_
      congr 1
      rw [sc,show Contour.Tilt.col = c from Sc]
      rw [← mul_div_assoc,mul_div_mul_left _ _ cr.ne']
    rw [m,weight_sum sum,sc]; push_cast
    have e : (c:ℝ)*(lengthScale (n/c):ℝ)*partialMean (lengthScale (n/c)) j =
        ∑ _ : Fin c, (lengthScale (n/c):ℝ)*partialMean (lengthScale (n/c)) j := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    rw [e,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => pre (F i) (hF i) j).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc (c:ℝ),mul_assoc (c:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fac (by positivity)) cr.le
  · intro z s lo hi
    have hi' : s ≤ lengthScale (n/c) := by
      rw [show Contour.Tilt.col = c from Sc,show Contour.Tilt.scale d = c*_ from eq] at hi
      exact Nat.le_of_mul_le_mul_left hi hc
    have a := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin c))) =>
      ang d le (F i) (hF i).tests z s lo hi'
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_comm] at a
    rw [sc]
    refine le_trans (le_of_eq ?_) (a.trans (le_of_eq ?_))
    · ring
    · congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_mul,sum]; push_cast; rfl

end SignLaws.Colours
