import TailDrop

/-! Finite interval-mixture version of the two tail tests. The functions
openCell and closedCell evaluate the right and left limits of each
density at the boundary, respectively. The partition into intervals and
the exact Bernstein certificates are external inputs. -/
namespace TailDrop
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {ι : Type*}

def openCell (m t y : F) := if t < y then (y-m)⁻¹ else 0

def closedCell (m t y : F) := if t ≤ y then (y-m)⁻¹ else 0

def tailTerm (m t y : F) := max (y-t) 0 / (y-m)

def envelope (B : F → F) (m L y : F) := (max (y-L) 0 - B y)/(y-m)

def indicator (m a b y : F) := openCell m a y - 2*closedCell m b y

theorem open_le (m a t y : F) (hm : m < t) (ht : t ≤ a) :
    openCell m a y ≤ openCell m t y := by
  unfold openCell
  by_cases h : a < y
  · rw [if_pos h, if_pos (ht.trans_lt h)]
  rw [if_neg h]
  split
  · rename_i u
    exact inv_nonneg.mpr (sub_nonneg.mpr (hm.trans u).le)
  exact le_rfl

theorem closed_le (m b z y : F) (hm : m < b) (ht : b ≤ z) :
    closedCell m z y ≤ closedCell m b y := by
  unfold closedCell
  by_cases h : z ≤ y
  · rw [if_pos h, if_pos (ht.trans h)]
  rw [if_neg h]
  split
  · rename_i u
    exact inv_nonneg.mpr (sub_nonneg.mpr (hm.trans_le u).le)
  exact le_rfl

theorem indicator_le (S : Finset ι) (mass Z : ι → F) (m a b t z : F)
    (hn : ∀ i ∈ S, 0 ≤ mass i)
    (mt : m < t) (mb : m < b) (ta : t ≤ a) (bz : b ≤ z) :
    avg S mass (fun i => indicator m a b (Z i)) ≤
      avg S mass (fun i => openCell m t (Z i)) -
        2*avg S mass (fun i => closedCell m z (Z i)) := by
  have p := avg_add S mass (fun i => openCell m t (Z i))
      (fun i => closedCell m z (Z i)) 1 (-2)
  simp only [one_mul,neg_mul,← sub_eq_add_neg] at p
  rw [←p]
  apply avg_le hn
  intro i _
  unfold indicator
  linarith only [open_le m a t (Z i) mt ta, closed_le m b z (Z i) mb bz]

theorem envelope_le (S : Finset ι) (mass Z : ι → F) (B : F → F) (m L t K : F)
    (hn : ∀ i ∈ S, 0 ≤ mass i)
    (mt : m < t) (vanish : ∀ y ≤ m, B y = 0)
    (dominates : ∀ y, K * max (y-t) 0 ≤ B y) :
    avg S mass (fun i => envelope B m L (Z i)) ≤
      avg S mass (fun i => tailTerm m L (Z i)) -
        K * avg S mass (fun i => tailTerm m t (Z i)) := by
  have p := avg_add S mass (fun i => tailTerm m L (Z i))
      (fun i => tailTerm m t (Z i)) 1 (-K)
  simp only [one_mul,neg_mul,← sub_eq_add_neg] at p
  rw [←p]
  apply avg_le hn
  intro i _
  unfold envelope tailTerm
  rw [sub_div,←mul_div_assoc]
  rcases le_or_gt (Z i) m with v|v
  · rw [vanish _ v, max_eq_right (sub_nonpos.mpr (v.trans mt.le)), mul_zero]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (dominates _) (sub_nonneg.mpr v.le)) _

/-- The maximum over all u in [l,h] need only dominate the term
associated with t and be zero below m. The last range uses the zero
indicator and hence does not require a finite upper endpoint. -/
theorem mixtureDrop (S : Finset ι) (mass Z : ι → F) (n : ℕ) (cs ref eps : ℕ → F)
    (B : F → F) (G : F → F)
    (m bound t z w u d L R Y a b g e err : F)
    (hw : 0 < w) (hu : w ≤ u) (hz : z ≤ 2*t+d) (sep : t+u ≤ z)
    (hn : ∀ i ∈ S, 0 ≤ mass i) (hg : 0 ≤ g) (he : 0 ≤ e)
    (mt : m < t)
    (cells : G = (fun _ => 0) ∨ (G = indicator m a b ∧ m < b ∧ t ≤ a ∧ b ≤ z))
    (vanish : ∀ y ≤ m, B y = 0)
    (dominates : ∀ y, (2*(t+d)/w-1) * max (y-t) 0 ≤ B y)
    (bp : 0 < bound) (mb : |m| ≤ bound)
    (errors : ∀ j ≤ n, |moments S mass Z m j - ref j| ≤ eps j)
    (negative : e*err < lowerValue n cs ref eps (-bound) bound)
    (positive : e*err < lowerValue n cs ref eps bound bound)
    (pointwise : ∀ y, poly n cs y ≤ g*G y + e*envelope B m L y)
    (last : u * avg S mass (fun i => closedCell m z (Z i)) ≤ R)
    (before : avg S mass (fun i => tailTerm m t (Z i)) - R ≤
       (z-u-t)*avg S mass (fun i => openCell m t (Z i)))
    (le : avg S mass (fun i => tailTerm m L (Z i)) ≤ Y)
    (pl : (Y-err)*R ≤ (avg S mass (fun i => tailTerm m t (Z i)))^2) :
    2 * avg S mass (fun i => closedCell m z (Z i)) ≤
        avg S mass (fun i => openCell m t (Z i)) := by
  refine drop S mass (fun i => poly n cs (Z i)) (fun i => G (Z i))
    (fun i => envelope B m L (Z i)) t z w u d _ _ _ R Y _ g e err hw hu hz sep ?_ ?_
    last before le pl hn hg he (fun i _ => pointwise _) ?_
    (envelope_le S mass Z B m L t _ hn mt vanish dominates)
    (margin S mass Z n cs ref eps m bound _ bp mb errors negative positive)
  · apply sum_nonneg
    intro i hi
    apply mul_nonneg (hn i hi)
    unfold openCell
    dsimp only
    split
    · rename_i h; exact inv_nonneg.mpr (sub_nonneg.mpr (mt.trans h).le)
    exact le_rfl
  · apply sum_nonneg
    intro i hi
    apply mul_nonneg (hn i hi)
    unfold tailTerm
    dsimp only
    rcases le_or_gt (Z i) t with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), zero_div]
    exact div_nonneg (le_max_right _ _) (sub_nonneg.mpr (mt.trans h).le)
  · intro fail
    rcases cells with h|⟨h,c,v,q⟩
    · simp [h,avg]
    rw [h]
    exact (indicator_le S mass Z m a b t z hn mt c v q).trans (sub_nonpos.mpr fail.le)

#print axioms indicator_le
#print axioms envelope_le
#print axioms mixtureDrop

theorem lastWindow (S : Finset ι) (mass Z : ι → F) (m z u : F)
    (hn : ∀ i ∈ S, 0 ≤ mass i) (hu : 0 ≤ u) (mz : m < z-u) :
    u * avg S mass (fun i => closedCell m z (Z i)) ≤
      avg S mass (fun i => tailTerm m (z-u) (Z i)) := by
  unfold avg
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  dsimp only
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hn i hi)
  unfold closedCell tailTerm
  split
  · rename_i h
    rw [←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (le_max_of_le_left (by linarith only [h]))
      (sub_nonneg.mpr (by linarith only [h,hu,mz]))
  · rename_i h
    rcases le_or_gt (Z i) (z-u) with c|c
    · rw [max_eq_right (sub_nonpos.mpr c),zero_div,mul_zero]
    rw [mul_zero]
    exact div_nonneg (le_max_right _ _) (sub_nonneg.mpr (mz.trans c).le)

theorem nextWindow (S : Finset ι) (mass Z : ι → F) (m t v : F)
    (hn : ∀ i ∈ S, 0 ≤ mass i) (mt : m < t) (tv : t ≤ v) :
    avg S mass (fun i => tailTerm m t (Z i)) -
    avg S mass (fun i => tailTerm m v (Z i)) ≤
    (v-t)*avg S mass (fun i => openCell m t (Z i)) := by
  unfold avg
  rw [←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i hi
  dsimp only
  rw [←mul_sub,mul_left_comm (v-t)]
  apply mul_le_mul_of_nonneg_left _ (hn i hi)
  unfold openCell tailTerm
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr h.le),←sub_div,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (mt.trans h).le)
    linarith only [le_max_left (Z i-v) 0]
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),
        max_eq_right (sub_nonpos.mpr ((le_of_not_gt h).trans tv)),zero_div,sub_zero,mul_zero]

theorem monotoneTail (S : Finset ι) (mass Z : ι → F) (m y L : F)
    (hn : ∀ i ∈ S, 0 ≤ mass i) (my : m < y) (yl : y ≤ L) :
    avg S mass (fun i => tailTerm m L (Z i)) ≤
    avg S mass (fun i => tailTerm m y (Z i)) := by
  apply avg_le hn
  intro i _
  unfold tailTerm
  rcases le_or_gt (Z i) y with h|h
  · rw [max_eq_right (sub_nonpos.mpr (h.trans yl)),max_eq_right (sub_nonpos.mpr h)]
  exact div_le_div_of_nonneg_right (max_le_max (sub_le_sub_left yl _) le_rfl)
    (sub_nonneg.mpr (my.trans h).le)

/-- Main transfer. Only the midpoint estimate and the moment and Bernstein
certificate inputs remain once the row has been expressed as a mixture. -/
theorem fromMidpoint (S : Finset ι) (mass Z : ι → F) (n : ℕ) (cs ref eps : ℕ → F)
    (B : F → F) (G : F → F)
    (m bound t z w u d L y a b g e err : F)
    (hw : 0 < w) (hu : w ≤ u) (hz : z ≤ 2*t+d) (sep : t+u ≤ z)
    (hn : ∀ i ∈ S, 0 ≤ mass i) (hg : 0 ≤ g) (he : 0 ≤ e)
    (mt : m < t) (my : m < y) (yl : y ≤ L)
    (cells : G = (fun _ => 0) ∨ (G = indicator m a b ∧ m < b ∧ t ≤ a ∧ b ≤ z))
    (vanish : ∀ v ≤ m, B v = 0)
    (dominates : ∀ v, (2*(t+d)/w-1) * max (v-t) 0 ≤ B v)
    (bp : 0 < bound) (mb : |m| ≤ bound)
    (errors : ∀ j ≤ n, |moments S mass Z m j - ref j| ≤ eps j)
    (negative : e*err < lowerValue n cs ref eps (-bound) bound)
    (positive : e*err < lowerValue n cs ref eps bound bound)
    (pointwise : ∀ v, poly n cs v ≤ g*G v + e*envelope B m L v)
    (pl : (avg S mass (fun i => tailTerm m y (Z i))-err) *
      avg S mass (fun i => tailTerm m (z-u) (Z i)) ≤
        (avg S mass (fun i => tailTerm m t (Z i)))^2) :
    2 * avg S mass (fun i => closedCell m z (Z i)) ≤
        avg S mass (fun i => openCell m t (Z i)) := by
  have v : t ≤ z-u := by linarith only [sep]
  exact mixtureDrop S mass Z n cs ref eps B G m bound t z w u d L _ _ a b g e err
    hw hu hz sep hn hg he mt cells vanish dominates bp mb errors negative positive pointwise
    (lastWindow S mass Z m z u hn (hw.le.trans hu) (mt.trans_le v))
    (nextWindow S mass Z m t (z-u) hn mt v) (monotoneTail S mass Z m y L hn my yl) pl

#print axioms lastWindow
#print axioms nextWindow
#print axioms monotoneTail
#print axioms fromMidpoint
end TailDrop
