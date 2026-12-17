import MomentClosure

/-! Smoothing in Section 7. The centred uniform interval of half-width q
is represented by its algebraic moments, without any integration theory. -/
namespace RawMoments
open Finset
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {M : ℕ → F} {q : F}
set_option maxHeartbeats 1500000

def uniform : ℕ → F := fun j => if j % 2 = 0 then 1 / ((j:F)+1) else 0

def jitter (M : ℕ → F) (q : F) := combine 1 q M uniform

theorem jitter2 (hn : 0 ≤ q) (hu : q ≤ 1/76) (h : Standard M) :
    box (jitter M q 2) 1 (1000058/1000000) := by
  have r :=
      (((exactBox (1:F)).scale (q^2/3) (by apply div_nonneg <;> positivity)).add
      (exactBox (1:F)))
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [jitter, combine, uniform, sum_range_succ, Nat.choose, h.zero, h.one, h.two]
    ring
  · linarith only [pow_nonneg hn 2]
  · linarith only [pow_le_pow_left₀ hn hu 2]

theorem jitter3 (q : F) (h : Standard M) :
    box (jitter M q 3) (-(1/1000)) (1/1000) := by
  refine box.congr h.three ?_
  norm_num [jitter, combine, uniform, sum_range_succ, Nat.choose, h.zero, h.one, h.two]

theorem jitter4 (hn : 0 ≤ q) (hu : q ≤ 1/76) (h : Standard M) :
    box (jitter M q 4) (2999/1000) (30034/10000) := by
  have r :=
      ((((exactBox (1:F)).scale (q^4/5) (by apply div_nonneg <;> positivity)).add
      ((exactBox (1:F)).scale (6*q^2/3) (by apply div_nonneg <;> positivity))).add
      h.four)
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [jitter, combine, uniform, sum_range_succ, Nat.choose, h.zero, h.one, h.two]
    ring
  · linarith only [pow_nonneg hn 4,pow_nonneg hn 2]
  · linarith only [pow_le_pow_left₀ hn hu 4,pow_le_pow_left₀ hn hu 2]

theorem jitter5 (hn : 0 ≤ q) (hu : q ≤ 1/76) (h : Standard M) :
    box (jitter M q 5) (-(1501/100000)) (1501/100000) := by
  have r :=
      ((h.three.scale (10*q^2/3) (by apply div_nonneg <;> positivity)).add
      h.five)
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [jitter, combine, uniform, sum_range_succ, Nat.choose, h.zero, h.one, h.two]
    ring
  all_goals linarith only [pow_le_pow_left₀ hn hu 2]

theorem jitter6 (hn : 0 ≤ q) (hu : q ≤ 1/76) (h : Standard M) :
    box (jitter M q 6) (1498/100) (15053/1000) := by
  have r :=
      (((((exactBox (1:F)).scale (q^6/7) (by apply div_nonneg <;> positivity)).add
      ((exactBox (1:F)).scale (15*q^4/5) (by apply div_nonneg <;> positivity))).add
      (h.four.scale (15*q^2/3) (by apply div_nonneg <;> positivity))).add
      h.six)
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [jitter, combine, uniform, sum_range_succ, Nat.choose, h.zero, h.one, h.two]
    ring
  · linarith only [pow_nonneg hn 6,pow_nonneg hn 4,pow_nonneg hn 2]
  · linarith only [pow_le_pow_left₀ hn hu 6,pow_le_pow_left₀ hn hu 4,pow_le_pow_left₀ hn hu 2]

theorem jitter7 (hn : 0 ≤ q) (hu : q ≤ 1/76) (h : Standard M) :
    box (jitter M q 7) (-(1501/10000)) (1501/10000) := by
  have r :=
      (((h.three.scale (35*q^4/5) (by apply div_nonneg <;> positivity)).add
      (h.five.scale (21*q^2/3) (by apply div_nonneg <;> positivity))).add
      h.seven)
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [jitter, combine, uniform, sum_range_succ, Nat.choose, h.zero, h.one, h.two]
    ring
  all_goals linarith only [pow_le_pow_left₀ hn hu 4,pow_le_pow_left₀ hn hu 2]

theorem jitter8 (hn : 0 ≤ q) (hu : q ≤ 1/76) (h : Standard M) :
    box (jitter M q 8) 104 (106025/1000) := by
  have r :=
      ((((((exactBox (1:F)).scale (q^8/9) (by apply div_nonneg <;> positivity)).add
      ((exactBox (1:F)).scale (28*q^6/7) (by apply div_nonneg <;> positivity))).add
      (h.four.scale (70*q^4/5) (by apply div_nonneg <;> positivity))).add
      (h.six.scale (28*q^2/3) (by apply div_nonneg <;> positivity))).add
      h.eight)
  refine box.enlarge (box.congr r ?_) ?_ ?_
  · norm_num [jitter, combine, uniform, sum_range_succ, Nat.choose, h.zero, h.one, h.two]
    ring
  · linarith only [pow_nonneg hn 8,pow_nonneg hn 6,pow_nonneg hn 4,pow_nonneg hn 2]
  · linarith only [pow_le_pow_left₀ hn hu 8,pow_le_pow_left₀ hn hu 6,pow_le_pow_left₀ hn hu 4,pow_le_pow_left₀ hn hu 2]

theorem Standard.jitter (h : Standard M) (hn : 0 ≤ q) (hu : q ≤ 1/76) :
    Jittered (RawMoments.jitter M q) := by
  refine ⟨?_,?_,jitter2 hn hu h, jitter3 q h, jitter4 hn hu h,
      jitter5 hn hu h, jitter6 hn hu h, jitter7 hn hu h, jitter8 hn hu h⟩
  · norm_num [RawMoments.jitter, RawMoments.combine, uniform, sum_range_succ, Nat.choose, h.zero]
  · norm_num [RawMoments.jitter, RawMoments.combine, uniform, sum_range_succ, Nat.choose, h.zero, h.one]

theorem Standard.smooth (h : Standard M) {σ : F} (hs : 38 ≤ σ) :
    Jittered (RawMoments.jitter M (1/(2*σ))) := by
  have hp : 0 < σ := by linarith only [hs]
  apply h.jitter (by apply div_nonneg <;> positivity)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hs]

#print axioms Standard.jitter
#print axioms Standard.smooth
end RawMoments
