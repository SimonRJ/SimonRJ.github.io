import RankBase
namespace OPAC.Durfee.Start

def b1 (t : Int) := 1980*t*t-30600*t+1440
def b2 (t : Int) := 3960*t*t-59400*t+303120
def b3 (t : Int) := 2970*t*t-45000*t
def b4 (t : Int) := 1056*t*t-15840*t+68544
def b5 (t : Int) := 150*t*t-2340*t
def bounds (t : Int) := b1 t≤model 1 t ∧ model 2 t≤b2 t ∧
    b3 t≤model 3 t ∧ model 4 t≤b4 t ∧ b5 t≤model 5 t
instance (t : Int) : Decidable (bounds t) := by unfold bounds;infer_instance
theorem initialBounds : ∀ t ∈ List.range 16, bounds t := by decide +kernel
theorem remBounds : ∀ r ∈ List.range 60,
    1440≤fringe 1 r ∧ fringe 2 r≤303120 ∧ 0≤fringe 3 r ∧ fringe 4 r≤68544 ∧ 0≤fringe 5 r := by
  decide +kernel
theorem envelopes (t : Int) (ht : 0≤t) : bounds t := by
  by_cases v : t<16
  · have q := initialBounds t.toNat (List.mem_range.mpr (by omega))
    rwa [Int.toNat_of_nonneg ht] at q
  have small := remBounds (t%60).toNat (List.mem_range.mpr (by omega))
  unfold bounds b1 b2 b3 b4 b5
  simp only [model,ite_eq_right (show ¬t<0 by omega),ite_eq_right v,quad,drift,evenL,oddL]
  split <;> simp only [Int.neg_mul] <;> omega

def sum5 (t m : Int) := model 1 t - model 2 (t-m) + model 3 (t-2*m) -
  model 4 (t-3*m) + model 5 (t-4*m)
def floor5 (t : Int) := 80*t*t-2700*t-500000
theorem square (z : Int) : 0≤z*z := by
  by_cases a : 0≤z
  · exact Int.mul_nonneg a a
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
theorem big (t : Int) (ht : 100≤t) : 0≤floor5 t := by
  have := square (t-100)
  unfold floor5;grind
theorem c1 (t : Int) (ht : 0≤t) : floor5 t≤b1 t := by
  have := square (t-8)
  unfold floor5 b1;grind
theorem c2 (a b : Int) (ha : 0≤a) (hb : 0≤b) :
    floor5 (a+2*b)≤b1 (a+2*b)-b2 b := by
  have := square (a-8)
  have := square b
  have := Int.mul_nonneg ha hb
  unfold floor5 b1 b2;grind
theorem c3 (a b : Int) (ha : 0≤a) (hb : 0≤b) :
    floor5 (2*a+3*b)≤b1 (2*a+3*b)-b2 (a+2*b)+b3 b := by
  have := square a
  have := square (b-2)
  have := Int.mul_nonneg ha hb
  unfold floor5 b1 b2 b3;grind
theorem c4 (a b : Int) (ha : 0≤a) (hb : 0≤b) :
    floor5 (3*a+4*b)≤b1 (3*a+4*b)-b2 (2*a+3*b)+b3 (a+2*b)-b4 b := by
  have := square (a-2)
  have := square (b-1)
  have := Int.mul_nonneg ha hb
  unfold floor5 b1 b2 b3 b4;grind
theorem c5 (a b : Int) (ha : 0≤a) (hb : 0≤b) :
    floor5 (4*a+b)≤b1 (4*a+b)-b2 (3*a+b)+b3 (2*a+b)-b4 (a+b)+b5 b := by
  have := square (a-1)
  have := square b
  have := Int.mul_nonneg ha hb
  unfold floor5 b1 b2 b3 b4 b5;grind
#print axioms c5

theorem longRange (m t : Int) (p : 0≤m) (w : 100≤t) : 0≤sum5 t m := by
  have l := big t w
  have z := (envelopes t (by omega)).1
  unfold sum5
  by_cases a : t<m
  · rw [neg 2 _ (by omega),neg 3 _ (by omega),neg 4 _ (by omega),neg 5 _ (by omega)]
    have := c1 t (by omega);omega
  have u := (envelopes (t-m) (by omega)).2.1
  by_cases b : t<2*m
  · rw [neg 3 _ (by omega),neg 4 _ (by omega),neg 5 _ (by omega)]
    have v := c2 (2*m-t) (t-m) (by omega) (by omega)
    rw [show 2*m-t+2*(t-m)=t by omega] at v
    omega
  have k := (envelopes (t-2*m) (by omega)).2.2.1
  by_cases c : t<3*m
  · rw [neg 4 _ (by omega),neg 5 _ (by omega)]
    have v := c3 (3*m-t) (t-2*m) (by omega) (by omega)
    rw [show 2*(3*m-t)+3*(t-2*m)=t by omega,show 3*m-t+2*(t-2*m)=t-m by omega] at v
    omega
  have q := (envelopes (t-3*m) (by omega)).2.2.2.1
  by_cases d : t<4*m
  · rw [neg 5 _ (by omega)]
    have v := c4 (4*m-t) (t-3*m) (by omega) (by omega)
    rw [show 3*(4*m-t)+4*(t-3*m)=t by omega,show 2*(4*m-t)+3*(t-3*m)=t-m by omega,
      show 4*m-t+2*(t-3*m)=t-2*m by omega] at v
    omega
  have s := (envelopes (t-4*m) (by omega)).2.2.2.2
  have v := c5 m (t-4*m) p (by omega)
  rw [show 4*m+(t-4*m)=t by omega,show 3*m+(t-4*m)=t-m by omega,
    show 2*m+(t-4*m)=t-2*m by omega,show m+(t-4*m)=t-3*m by omega] at v
  omega
#print axioms longRange
end OPAC.Durfee.Start
