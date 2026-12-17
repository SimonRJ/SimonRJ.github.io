import GridValid
namespace Grid
open Horner TailData TailDrop
set_option maxHeartbeats 2800000

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem scaledRight (r : Record) (hr : r ∈ table) (y : F) (m : ℤ) (hy : threshold ≤ y)
    (pass : right r m = true) :
    (y-m/(D:F))*poly 8 r.cs y ≤ r.g*jump r y + r.e*(y-threshold-boundPenalty r y) := by
  have dp : (0:F)<D := by unfold D; norm_num
  have sl : (lo r:F)=D*r.left := by
    unfold lo Record.left
    rw [show (D/100:ℤ) = 1966080 by decide]
    unfold D; push_cast; ring
  have sh : (hi r:F)=D*r.right := by
    unfold hi Record.right
    rw [show (D/100:ℤ) = 1966080 by decide]
    unfold D; push_cast; ring
  have sL : (L:F) = (D:F)*threshold := by
    rw [show L=281280512 by decide]; unfold D threshold; push_cast;ring
  have sT : (t r:F) = D*((r.right:F)+27/1000) := by
    unfold t;rw [show (27*(D/1000):ℤ)=5308416 by decide, Int.cast_add,sh]
    unfold D;push_cast; ring
  have sK : (k r:F) = D*(2*(r.left:F)-137/1000) := by
    unfold k;rw [show (137*(D/1000):ℤ)=26935296 by decide,Int.cast_sub,Int.cast_mul,sl]
    unfold D;push_cast;ring
  have sU : (u r:F) = D*(2*(r.left:F)+137/1000-3/10) := by
    unfold u;rw [show f=32047104 by decide,Int.cast_sub,Int.cast_mul,sl]
    unfold D;push_cast;ring
  have sV : (v r:F) = D*(2*(r.right:F)+137/1000-3/10) := by
    unfold v;rw [show f=32047104 by decide,Int.cast_sub,Int.cast_mul,sh]
    unfold D;push_cast;ring
  obtain ⟨lowr,_,which⟩ := intervals r hr
  have ll : (190:F)/100 ≤ r.left := by
    unfold Record.left
    exact div_le_div_of_nonneg_right (by exact_mod_cast lowr) (by norm_num)
  have lr : (r.left:F) ≤ r.right := by
    unfold Record.left Record.right
    have d : r.lo ≤ r.hi := by omega
    exact div_le_div_of_nonneg_right (by exact_mod_cast d) (by norm_num)
  have rlo : ∀ (a : ℤ) (x : F), (a:F)=D*x → x ≤ y → (a:F) ≤ D*y := by
    intro a x e d;rw [e]; exact mul_le_mul_of_nonneg_left d dp.le
  have rhi : ∀ (a : ℤ) (x : F), (a:F)=D*x → y ≤ x → (D:F)*y ≤ a := by
    intro a x e d;rw [e];exact mul_le_mul_of_nonneg_left d dp.le
  obtain ⟨h0,p⟩ := Bool.and_eq_true_iff.mp pass
  unfold boundPenalty
  by_cases yl : y<r.left
  · have j : jump r y=0 := by
      unfold jump leftJump rightJump
      rw [if_neg (by linarith),if_neg (by linarith)];ring
    rw [if_pos yl,j]
    exact before_ok r y m (segment_ok _ _ _ _ _ h0 (rlo _ _ sL hy) (rhi _ _ sl yl.le))
  rw [if_neg yl]
  rcases which with short|last
  · have n : r.lo ≠ 300 := by omega
    rw [if_neg n] at p
    simp only [Bool.and_eq_true] at p
    obtain ⟨⟨⟨⟨p1,p2⟩,p3⟩,p4⟩,p5⟩ := p
    have eq : (r.right:F)=r.left+2/100 := by
      unfold Record.left Record.right;rw [short.1];push_cast;ring
    by_cases yu : y<2*r.left+137/1000-3/10
    · rw [if_pos yu]
      by_cases yt : r.right+27/1000<y
      · have j : jump r y=↑(1:ℤ) := by
          unfold jump leftJump rightJump;rw [if_pos yt,if_neg (by linarith)];simp
        rw [j]
        exact line_ok r y m 1 _ _ sl
          (segment_ok _ _ _ _ _ p2 (rlo _ _ sT yt.le) (rhi _ _ sU yu.le))
      have j : jump r y=↑(0:ℤ) := by
        unfold jump leftJump rightJump;rw [if_neg yt,if_neg (by linarith)];simp
      rw [j]
      exact line_ok r y m 0 _ _ sl (segment_ok _ _ _ _ _ p1
        (rlo _ _ sl (le_of_not_gt yl)) (rhi _ _ sT (le_of_not_gt yt)))
    rw [if_neg yu]
    have yt : r.right+27/1000 < y := by linarith
    by_cases yv : y<2*r.right+137/1000-3/10
    · rw [if_pos (Or.inl yv)]
      by_cases yk : 2*r.left-137/1000 ≤ y
      · have j : jump r y=↑(-1:ℤ) := by
          unfold jump leftJump rightJump;rw [if_pos yt, if_pos yk];push_cast;ring
        rw [j]
        exact quad_ok _ _ _ (-1) (segment_ok _ _ _ _ _ p4
          (rlo _ _ sK yk) (rhi _ _ sV yv.le))
      have j : jump r y=↑(1:ℤ) := by
        unfold jump leftJump rightJump;rw [if_pos yt,if_neg yk];simp
      rw [j]
      exact quad_ok _ _ _ 1 (segment_ok _ _ _ _ _ p3
        (rlo _ _ sU (le_of_not_gt yu)) (rhi _ _ sK (by linarith)))
    have j : jump r y=↑(-1:ℤ) := by
      unfold jump leftJump rightJump;rw [if_pos yt,if_pos (by linarith)];push_cast;ring
    rw [if_neg (not_or.mpr ⟨yv,n⟩),j]
    exact line_ok r y m (-1) _ _ sh (point _ _ _ p5 (rlo _ _ sV (le_of_not_gt yv)))
  rw [if_pos last.1] at p
  obtain ⟨p1,p2⟩ := Bool.and_eq_true_iff.mp p
  have ze : (r.g:F)=0 := by simp [Record.g,last.2.2]
  rw [ze]
  by_cases yu : y<2*r.left+137/1000-3/10
  · rw [if_pos yu]
    have z := line_ok r y m 0 _ _ sl (segment_ok _ _ _ _ _ p1
      (rlo _ _ sl (le_of_not_gt yl)) (rhi _ _ sU yu.le))
    simpa only [ze,zero_mul] using z
  rw [if_neg yu,if_pos (Or.inr last.1)]
  have z := quad_ok _ _ _ 0 (point _ _ _ p2 (rlo _ _ sU (le_of_not_gt yu)))
  simpa only [ze,zero_mul] using z

theorem toValid (r : Record) (hr : r ∈ table) (pass : test r = true) : Valid r F := by
  simp only [test,Bool.and_eq_true] at pass
  obtain ⟨⟨p,l⟩,u⟩ := pass
  refine ⟨fun y hy => low r y p hy,?_⟩
  intro y m hy hm
  rcases hm with e|e
  · have z : m= ((-(11*(D/100)):ℤ):F)/(D:F) := by
      rw [e, show (-(11*(D/100)):ℤ) = -21626880 by decide]
      unfold D;push_cast;ring
    rw [z];exact scaledRight r hr y _ hy l
  have z : m= ((11*(D/100):ℤ):F)/(D:F) := by
    rw [e, show (11*(D/100):ℤ) = 21626880 by decide]
    unfold D;push_cast;ring
  rw [z];exact scaledRight r hr y _ hy u

#print axioms toValid
end Grid
