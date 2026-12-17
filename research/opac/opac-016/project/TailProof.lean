import TailRanges

/-!
Transfer of the 56 records to the interval-mixture inequality. Each Valid
hypothesis is a pointwise polynomial inequality. The two numerical margins
and the coverage of the parameter t are already theorems of this development.
-/
namespace TailData
open Finset TailDrop
set_option maxHeartbeats 1400000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def jumps (r : Record) (m : F) : F → F :=
  if r.lo = 300 then fun _ => 0 else
    indicator m (r.right+27/1000) (2*r.left-137/1000)

theorem zeroPenalty (r : Record) (hr : r ∈ table) (v : F) (hv : v ≤ threshold) :
    boundPenalty r v = 0 := by
  have h := (row_bounds (F:=F) r hr).1
  unfold threshold at hv
  rw [boundPenalty,if_pos (show v < r.left by linarith only [h,hv])]

theorem dominates (r : Record) (hr : r ∈ table) (t : F) (ht : Contains r t) (v : F) :
    (2*(t+137/1000)/(3/5)-1)*max (v-t) 0 ≤ boundPenalty r v := by
  obtain ⟨l,h⟩ := row_bounds (F:=F) r hr
  obtain ⟨lt,th⟩ := ht
  unfold boundPenalty
  split
  · rename_i vl
    rw [max_eq_right (sub_nonpos.mpr (vl.le.trans lt)),mul_zero]
  · rename_i vl
    have pl : 0 ≤ 2*((r.left:F)+137/1000)/(3/5)-1 := by linarith only [l]
    split
    · rename_i cl
      rcases le_total v t with q|q
      · rw [max_eq_right (sub_nonpos.mpr q),mul_zero]
        exact mul_nonneg pl (sub_nonneg.mpr (le_of_not_gt vl))
      rw [max_eq_left (sub_nonneg.mpr q)]
      have first := mul_nonneg (sub_nonneg.mpr lt)
        (show 0 ≤ t+r.left+137/1000-3/10-v by linarith only [cl,lt])
      linarith only [first]
    · split
      · rcases le_total v t with q|q
        · rw [max_eq_right (sub_nonpos.mpr q),mul_zero]
          exact div_nonneg (sq_nonneg _) (by norm_num)
        rw [max_eq_left (sub_nonneg.mpr q)]
        rw [show 2*((3:F)/5)=6/5 by ring]
        linarith only [sq_nonneg (2*t-(v+3/10-137/1000))]
      · rename_i upper
        obtain ⟨u,a⟩ := not_or.mp upper
        have b := th.resolve_right a
        have tv : t ≤ v := by linarith only [b,u,h,l]
        rw [max_eq_left (sub_nonneg.mpr tv)]
        have second := mul_nonneg (sub_nonneg.mpr b)
          (show 0 ≤ v+3/10-137/1000-t-r.right by linarith only [u,b])
        linarith only [second]

omit [IsStrictOrderedRing F] in
theorem dividedJump (r : Record) (hr : r ∈ table) (m v : F) :
    r.g * jumps r m v = (r.g * jump r v) / (v-m) := by
  unfold jumps
  split
  · rename_i h
    have z := (record_shape r hr).2.2 h
    simp [Record.g,z]
  · unfold indicator openCell closedCell jump leftJump rightJump
    rw [div_eq_mul_inv]
    split <;> split <;> ring

theorem zeroJump (r : Record) (hr : r ∈ table) (v : F) (hv : v ≤ threshold) :
    jump r v = 0 := by
  obtain ⟨l,h⟩ := row_bounds (F:=F) r hr
  unfold threshold at hv
  unfold jump leftJump rightJump
  rw [if_neg (show ¬ (r.right:F)+27/1000 < v by linarith only [l,h,hv]),
      if_neg (show ¬ 2*(r.left:F)-137/1000 ≤ v by linarith only [l,hv])]
  ring

theorem pointwise (r : Record) (hr : r ∈ table) (valid : Valid r F)
    (m : F) (hm : |m| ≤ 11/100) (v : F) :
    poly 8 r.cs v ≤ r.g * jumps r m v + r.e * envelope (boundPenalty r) m threshold v := by
  rw [dividedJump r hr m v]
  unfold envelope
  rcases le_total v threshold with hv|hv
  · rw [zeroJump r hr v hv,zeroPenalty r hr v hv,max_eq_right (sub_nonpos.mpr hv)]
    simpa only [mul_zero,sub_zero,zero_div,add_zero] using valid.1 v hv
  rw [max_eq_left (sub_nonneg.mpr hv),←mul_div_assoc,←add_div]
  obtain ⟨l,h⟩ := abs_le.mp hm
  have p : 0 < v-m := by unfold threshold at hv; linarith only [h,hv]
  apply (le_div_iff₀ p).mpr
  rcases le_total 0 (poly 8 r.cs v) with u|u
  · have z := valid.2 v (-(11/100)) hv (Or.inl rfl)
    have c := mul_le_mul_of_nonneg_right l u
    linarith only [c,z]
  · have z := valid.2 v (11/100) hv (Or.inr rfl)
    have c := mul_le_mul_of_nonpos_right h u
    linarith only [c,z]

#print axioms zeroPenalty
#print axioms dominates
#print axioms dividedJump
#print axioms zeroJump
#print axioms pointwise

/-- Once the pointwise certificates hold, the complementary midpoint and
moment inputs imply the two-to-one density comparison for all t ≥ 1.9. -/
theorem tailConclusion {ι : Type*} (S : Finset ι) (mass Z : ι → F)
    (m t z y u : F)
    (valid : ∀ r ∈ table, Valid r F)
    (hn : ∀ i ∈ S, 0 ≤ mass i) (hm : |m| ≤ 11/100)
    (ht : 19/10 ≤ t) (hu : 3/5 ≤ u)
    (hz : z ≤ 2*t+137/1000) (sep : t+u ≤ z)
    (zlo : 2*t-137/1000 ≤ z)
    (my : m < y) (yl : y ≤ threshold)
    (errors : ∀ j ≤ 8, |moments S mass Z m j - ref j| ≤ eps j)
    (pl : (avg S mass (fun i => tailTerm m y (Z i))-1/2000) *
      avg S mass (fun i => tailTerm m (z-u) (Z i)) ≤
        (avg S mass (fun i => tailTerm m t (Z i)))^2) :
    2 * avg S mass (fun i => closedCell m z (Z i)) ≤
        avg S mass (fun i => openCell m t (Z i)) := by
  obtain ⟨r,hr,inRange⟩ := cover t ht
  obtain ⟨neg,pos⟩ := bothMargins (F:=F) r hr
  have mt := (abs_le.mp hm).2
  have l := (row_bounds (F:=F) r hr).1
  have hg : 0 ≤ (r.g:F) := div_nonneg (by positivity) (by positivity)
  have he : 0 ≤ (r.e:F) := div_nonneg (by positivity) (by positivity)
  refine fromMidpoint S mass Z 8 r.cs ref eps (boundPenalty r) (jumps r m)
    m (11/100) t z (3/5) u (137/1000) threshold y (r.right+27/1000) (2*r.left-137/1000)
    r.g r.e (1/2000) (by norm_num) hu hz sep hn hg he (by linarith only [mt,ht]) my yl
    ?_ ?_ (dominates r hr t inRange) (by norm_num) hm errors ?_ ?_
    (pointwise r hr (valid r hr) m hm) pl
  · unfold jumps
    split
    · exact Or.inl rfl
    · rename_i finite
      have h := inRange.2.resolve_right finite
      refine Or.inr ⟨rfl,?_,?_,?_⟩
      · linarith only [mt,l]
      · linarith only [h]
      · linarith only [inRange.1,zlo]
  · intro v hv
    apply zeroPenalty r hr v
    unfold threshold
    linarith only [hv,mt]
  · linarith only [neg]
  · linarith only [pos]

#print axioms tailConclusion
end TailData
