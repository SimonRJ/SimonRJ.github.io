import Margin

namespace Edge16
variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- The measurements have already been divided by their positive scale. -/
theorem secondKnot (x y z w X Y Z W e : α)
    (ax : |x| ≤ 2^53) (ay : |y| ≤ 2^53)
    (az : |z| ≤ 2^53) (aw : |w| ≤ 2^53)
    (ex : |X-x| ≤ e) (ey : |Y-y| ≤ e)
    (ez : |Z-z| ≤ e) (ew : |W-w| ≤ e)
    (error : 2^110*e ≤ 1) (gap : 1 ≤ 2^41*(y*z-x*w)) :
    0 < Y*Z-X*W := by
  have hx : |X| ≤ 2^54 := by
    obtain ⟨a,b⟩ := abs_le.mp ax
    obtain ⟨c,d⟩ := abs_le.mp ex
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d,error]
  have hy : |Y| ≤ 2^54 := by
    obtain ⟨a,b⟩ := abs_le.mp ay
    obtain ⟨c,d⟩ := abs_le.mp ey
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d,error]
  have a := (abs_le.mp (Effective.product_error Y Z y z (2^54) e hy
    (by linarith only [az]) ey ez)).1
  have b := (abs_le.mp (Effective.product_error X W x w (2^54) e hx
    (by linarith only [aw]) ex ew)).2
  linarith only [a,b,error,gap]

theorem fromMeasurements (l m r c i : α)
    (positive : 0 < (c*i*(m-l))*(c*i*(r-m)) -
      (c*m)*(c*i*i*((r-m)-(m-l)))) : l*r < m*m := by
  have eq : (c*i*(m-l))*(c*i*(r-m)) -
      (c*m)*(c*i*i*((r-m)-(m-l))) = (c*i)^2*(m*m-l*r) := by ring
  rw [eq] at positive
  exact sub_pos.mp (pos_of_mul_pos_right positive (sq_nonneg _))

#print axioms secondKnot
#print axioms fromMeasurements
end Edge16
