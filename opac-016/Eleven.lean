import Closure
namespace OPAC016

def cut (m : ZSeq) (d : ℤ) : ZSeq := fun i => if i < d then m i else 0
def smooth (m : ZSeq) : ZSeq := fun i => m i + m (i-1)

theorem cutTP (m : ZSeq) (d : ℤ) (supp : Supported m d)
    (lc : ∀ i, i ≤ d-2 → m (i-1)*m (i+1) ≤ m i*m i) : TP (cut m d) := by
  apply tp_of_lc (n:=d-1)
  · intro i
    constructor
    · intro h; simp only [cut,if_pos (show i<d by omega)]
      exact (supp i).1 (by omega)
    · intro h
      unfold cut
      split
      · exact (supp i).2 (by omega)
      · rfl
  · intro i
    by_cases e : i ≤ d-2
    · simp only [cut, if_pos (show i-1<d by omega),if_pos (show i+1<d by omega),
        if_pos (show i<d by omega)]
      exact lc i e
    rw [show cut m d (i+1)=0 from if_neg (by omega),mul_zero]
    exact mul_self_nonneg _

theorem smoothLC (f : ZSeq) (tp : TP f) : LC (smooth f) := by
  intro i
  have a := tp.2 0 1 i (i+1) (by omega) (by omega)
  have b := tp.2 0 1 (i-1) i (by omega) (by omega)
  have c := tp.2 0 1 (i-1) (i+1) (by omega) (by omega)
  simp only [sub_zero,add_sub_cancel_right] at a b c
  unfold smooth
  rw [add_sub_cancel_right]
  linarith only [a,b,c]

theorem elevenTP (m : ZSeq) (d : ℤ) (supp : Supported m d)
    (lc : ∀ i, i ≤ d-2 → m (i-1)*m (i+1) ≤ m i*m i)
    (end0 : m d = 1) (end1 : m (d-1) = 4) (end2 : m (d-2) = 21)
    (end3 : smooth m (d-2) ≤ 125) : TP (smooth m) := by
  apply tp_of_lc (n:=d+1)
  · intro i
    unfold smooth
    constructor
    · intro h
      by_cases e : i=d+1
      · rw [e,add_sub_cancel_right,end0,(supp (d+1)).2 (by omega)]; omega
      have a := (supp i).1 (by omega)
      by_cases t : i=0
      · rw [(supp (i-1)).2 (by omega)]; omega
      have b := (supp (i-1)).1 (by omega)
      omega
    · intro h
      rw [(supp i).2 (by omega),(supp (i-1)).2 (by omega)]; omega
  · intro i
    by_cases e : i ≤ d-2
    · have h := smoothLC _ (cutTP m d supp lc) i
      simp only [smooth,cut,if_pos (show i-1<d by omega),if_pos (show i-1-1<d by omega),
        if_pos (show i<d by omega),if_pos (show i+1<d by omega),add_sub_cancel_right] at h
      simpa only [smooth,add_sub_cancel_right] using h
    have t : smooth m (d+1)=1 := by
      unfold smooth; rw [add_sub_cancel_right,end0,(supp (d+1)).2 (by omega)]; omega
    have u : smooth m d=5 := by unfold smooth; rw [end0,end1]; omega
    have v : smooth m (d-1)=25 := by
      unfold smooth; rw [show d-1-1=d-2 by omega,end1,end2]; omega
    by_cases z : i=d-1
    · rw [z,sub_add_cancel,v,u,show d-1-1=d-2 by omega]; omega
    by_cases q : i=d
    · rw [q,t,u,v]; omega
    rw [show smooth m (i+1)=0 by
          unfold smooth; rw [add_sub_cancel_right,(supp i).2 (by omega),
            (supp (i+1)).2 (by omega)]; omega,mul_zero]
    exact mul_self_nonneg _

theorem elevenTurn (m : ZSeq) (d : ℤ) (supp : Supported m d)
    (lc : ∀ i, i ≤ d-2 → m (i-1)*m (i+1) ≤ m i*m i)
    (end0 : m d = 1) (end1 : m (d-1) = 4) : Turn (diff m) := by
  intro i j ij fall
  unfold diff at *
  have low : 0 < i := by
    by_contra! h
    rw [(supp (i-1)).2 (by omega)] at fall
    by_cases t : 0 ≤ i ∧ i ≤ d
    · have := (supp i).1 t; omega
    · rw [(supp i).2 (by omega)] at fall; omega
  by_cases t : j<d
  · have z := (cutTP m d supp lc).2 0 1 i j (by omega) ij
    simp only [cut,sub_zero,if_pos (show i-1<d by omega),if_pos (show j-1<d by omega),
      if_pos (show i<d by omega),if_pos t] at z
    have q := mul_le_mul_of_nonneg_right (show m i ≤ m (i-1) by omega)
      ((supp (j-1)).1 (by omega)).le
    exact sub_nonpos.mpr (le_of_mul_le_mul_left (z.trans q) ((supp (i-1)).1 (by omega)))
  by_cases e : j=d
  · rw [e,end0,end1]; omega
  rw [(supp j).2 (by omega)]
  by_cases y : j=d+1
  · rw [y,add_sub_cancel_right,end0]; omega
  rw [(supp (j-1)).2 (by omega)]; omega
#print axioms elevenTP
#print axioms elevenTurn
end OPAC016
