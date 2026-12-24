import Std
namespace OPAC.Intervals

-- The rank r can be negative. The upper bound is deliberately strict.
def reduced (k m r i : Int) := r+k*m ≤ i ∧ i < r+k*(1-m)
theorem survive {k : Int} (positive : 0 < k) (m r i : Int) :
    (r ≤ i-k*m ∧ ¬r ≤ i-k*(1-m)) ↔ m ≤ 0 ∧ reduced k m r i := by
  unfold reduced
  constructor
  · intro h
    have le : m ≤ 0 := by
      by_cases g : m ≤ 0
      · exact g
      have := Int.mul_le_mul_of_nonneg_left (show 1-m≤m by omega) (show 0≤k by omega)
      omega
    exact ⟨le,by omega,by omega⟩
  · intro h; omega

def shrink (r m i : Int) := r+m+(i-r-3*m)/3
def expand (r m v j : Int) := r+3*m+3*(j-r-m)+(v-r)%3
theorem flatDown (r m i v : Int) (hi : reduced 3 m r i) (hv : i%3=v) :
    reduced 1 m r (shrink r m i) ∧ expand r m v (shrink r m i) = i := by
  unfold reduced at *
  unfold expand shrink
  omega

theorem flatUp (r m j v : Int) (hj : reduced 1 m r j) (hv : 0 ≤ v ∧ v < 3) :
    reduced 3 m r (expand r m v j) ∧ (expand r m v j)%3 = v ∧
    shrink r m (expand r m v j) = j := by
  unfold reduced at *
  unfold expand shrink
  omega

theorem invert (r m i : Int) : reduced 3 m r i ↔ reduced 3 m (-r) (2-i) := by
  unfold reduced; omega

-- Charge t is the charge before losing the zero bead.
def allowed (t j : Int) := t ≤ j ∧ j < 0 ∨ 0 ≤ j ∧ j < t
def charge (m j : Int) := if j < 0 then m else 1-m
def pairIndex (t : Int) := min t (1-t)

theorem toCharge (m j : Int) (h : m ≤ j ∧ j ≤ -m) :
    allowed (charge m j) j ∧ pairIndex (charge m j)=m := by
  unfold allowed charge pairIndex
  split <;> omega

theorem fromCharge (t j : Int) (h : allowed t j) :
    (pairIndex t ≤ j ∧ j ≤ -pairIndex t) ∧ charge (pairIndex t) j=t := by
  unfold allowed at h
  unfold charge pairIndex
  split <;> omega

theorem zeroToggle (u j : Int) :
    (j ≠ u → (allowed u j ↔ allowed (u+1) j)) ∧
    (allowed u u ↔ u<0) ∧ (allowed (u+1) u ↔ 0≤u) ∧
    (allowed u j → allowed (u+1) j →
      (pairIndex (u+1))%2 ≠ (pairIndex u)%2) ∧
    (pairIndex (if u<0 then u else u+1))%2=u%2 := by
  unfold allowed pairIndex
  split <;> omega

#print axioms survive
#print axioms flatDown
#print axioms flatUp
#print axioms invert
#print axioms toCharge
#print axioms fromCharge
#print axioms zeroToggle
end OPAC.Intervals
