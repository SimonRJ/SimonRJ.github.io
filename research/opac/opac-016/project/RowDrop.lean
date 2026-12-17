import MomentTail
import GridCheck

/-! Direct test on an unsmoothed discrete row. Only the discrete midpoint
estimate and raw moment bounds are required, along with the scale and mode
hypotheses. Neither interval-mixture data nor an Archimedean assumption is needed. -/
namespace TailData
open Finset TailDrop
set_option maxHeartbeats 1400000
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def boundary (μ σ : F) (i : ℕ) := ((i:F)-1/2-μ)/σ

def Midpoint (U : ℕ → F) (N : ℕ) (σ : F) : Prop :=
  ∀ a c d : ℕ, 2*(a:F)+2*σ/3 ≤ (d:F)+c →
    (tail U N d-1/2000)*tail U N c ≤ (tail U N a)^2

variable {U : ℕ → F} {μ σ : F} {N p a b c d D : ℕ}

theorem step_boundary (μ σ : F) (i : ℕ) :
    boundary μ σ (i+1) - boundary μ σ i = 1/σ := by
  unfold boundary
  push_cast
  ring

theorem rowDrop
    (end0 : U N = 0) (rise : ∀ i ≤ p, prior U i ≤ U i)
    (fall : ∀ i ≤ N, p+1 < i → U i ≤ prior U i)
    (hm : |((p:F)+1/2-μ)/σ| ≤ 11/100) (hs : 38 ≤ σ)
    (std : RawMoments.Standard (RawMoments.moment (range N) U (fun i => ((i:F)-μ)/σ)))
    (ha : a < N) (hb : b < N) (ht : 19/10 ≤ boundary μ σ a)
    (hu : 3/5 ≤ boundary μ σ (b+1)-boundary μ σ c) (sep : a ≤ c)
    (hz : boundary μ σ (b+1) ≤ 2*boundary μ σ a+137/1000)
    (zlo : 2*boundary μ σ a-137/1000 ≤ boundary μ σ (b+1))
    (my : p+1 < d) (yl : boundary μ σ d ≤ threshold)
    (pl : (tail U N d-1/2000)*tail U N c ≤ (tail U N a)^2) :
    2*U b ≤ U a := by
  let x := boundary μ σ
  let m := x (p+1)
  let h := 1/σ
  have sp : 0 < σ := by linarith only [hs]
  have pos : 0 < h := one_div_pos.mpr sp
  have step : ∀ i, x (i+1)-x i = h := step_boundary μ σ
  have mono := positions pos step
  have ma : |m| ≤ 11/100 := by
    have e : m = ((p:F)+1/2-μ)/σ := by unfold m x boundary; push_cast; ring
    rwa [e]
  have xl : x a ≤ x c := mono.monotone sep
  have ml : m ≤ x a := by linarith only [(abs_le.mp ma).2,ht]
  have mc := ml.trans xl
  have bc : x c < x (b+1) := by linarith only [hu]
  have mb : m ≤ x b := mc.trans (mono.monotone (Nat.lt_succ_iff.mp (mono.lt_iff_lt.mp bc)))
  let W := layer U x m h
  have nn : ∀ i ∈ range (N+1), 0 ≤ W i := by
    apply layer_sign _ _ pos
    · exact fun i _ e => rise i (Nat.lt_succ_iff.mp (mono.lt_iff_lt.mp e))
    exact fun i hi e => fall i hi (mono.lt_iff_lt.mp e)
  have err : ∀ j ≤ 8, |moments (range (N+1)) W x m j - ref j| ≤ eps j := by
    have se : ∀ j ≤ 8, |smooth U x N j - ref j| ≤ eps j := by
      apply smoothErrors std hs
      · intro i; unfold x boundary; ring
      intro i; unfold x boundary; push_cast; ring
    intro j hj
    rw [layer_moments end0 pos step]
    exact se j hj
  have result := Grid.verifiedDrop (range (N+1)) W x m (x a) (x (b+1)) (x d)
    (x (b+1)-x c) nn ma ht hu hz (by linarith only [xl]) zlo (mono my) yl err
  have corr := result (by
    rw [sub_sub_cancel,layer_tail end0 pos step ((mono my).le),
      layer_tail end0 pos step mc, layer_tail end0 pos step ml]
    exact pl)
  have z := mul_le_mul_of_nonneg_left corr pos.le
  rw [mul_left_comm h,layer_closed end0 pos step mb hb,layer_open end0 pos step ml ha] at z
  exact z

omit [Field F] [IsStrictOrderedRing F] in
/-- A finite bracket replaces both floor and ceiling operations. -/
theorem bracket {x : ℕ → F} {z : F} (lo : x 0 ≤ z) (hi : z ≤ x (b+1)) :
    ∃ k, x k ≤ z ∧ z ≤ x (k+1) := by
  induction b with
  | zero => exact ⟨0,lo,hi⟩
  | succ b ih =>
    rcases le_total z (x (b+1)) with u|u
    · exact ih u
    exact ⟨b+1,u,hi⟩

theorem rounded {x : ℕ → F} {h : F} (pos : 0 < h) (small : h ≤ 27/1000)
    (step : ∀ i, x (i+1)-x i = h)
    (hm : x (p+1) ≤ 11/100) (ht : 19/10 ≤ x a)
    (hz : x (b+1) ≤ 2*x a+137/1000) (zlo : 2*x a-11/100 ≤ x (b+1)) :
    ∃ c d, 3/5 ≤ x (b+1)-x c ∧ a ≤ c ∧ p+1 < d ∧ x d ≤ threshold ∧
      2*x a+2/3 ≤ x d+x c := by
  have mono := positions pos step
  have zero := mono.monotone (Nat.zero_le (p+1))
  obtain ⟨c,cl,ch⟩ := bracket (x:=x) (b:=b) (z:=x (b+1)-3/5)
    (by linarith only [hm,zero,zlo,ht]) (by linarith only)
  obtain ⟨k,kl,kh⟩ := bracket (x:=x) (b:=a) (z:=2*x a-x c+2/3)
    (by linarith only [hm,zero,hz,cl]) (by linarith only [ch,step c,small,zlo,ht,pos,step a])
  refine ⟨c,k+1,?_,?_,?_,?_,?_⟩
  · linarith only [cl]
  · apply mono.le_iff_le.mp
    linarith only [ch,step c,small,zlo,ht]
  · apply mono.lt_iff_lt.mp
    linarith only [kh,cl,hz,hm]
  · unfold threshold
    linarith only [kl,step k,ch,step c,zlo,small]
  linarith only [kh]

theorem farDrop
    (end0 : U N = 0) (rise : ∀ i ≤ p, prior U i ≤ U i)
    (fall : ∀ i ≤ N, p+1 < i → U i ≤ prior U i)
    (hm : |((p:F)+1/2-μ)/σ| ≤ 11/100) (hs : 38 ≤ σ)
    (std : RawMoments.Standard (RawMoments.moment (range N) U (fun i => ((i:F)-μ)/σ)))
    (hb : p+D+1 < N) (ht : 19/10 ≤ boundary μ σ (p+(D+1)/2+1))
    (pl : Midpoint U N σ) : 2*U (p+D+1) ≤ U (p+(D+1)/2+1) := by
  let a := p+(D+1)/2+1
  let b := p+D+1
  let x := boundary μ σ
  have sp : 0 < σ := by linarith only [hs]
  have pos : 0 < 1/σ := one_div_pos.mpr sp
  have small : 1/σ ≤ 27/1000 := (div_le_iff₀ sp).mpr (by linarith only [hs])
  have ma : |x (p+1)| ≤ 11/100 := by
    have e : x (p+1) = ((p:F)+1/2-μ)/σ := by unfold x boundary; push_cast; ring
    rwa [e]
  have mid : 0 ≤ x (b+1)-2*x a+x (p+1) ∧ x (b+1)-2*x a+x (p+1) ≤ 1/σ := by
    have e : x (b+1)-2*x a+x (p+1) =
        (((b+1:ℕ):F) - 2*(a:F)+(p+1:ℕ))/σ := by unfold x boundary; ring
    rw [e]
    have l : 2*a ≤ (b+1)+(p+1) := by unfold a b; omega
    have u : (b+1)+(p+1) ≤ 2*a+1 := by unfold a b; omega
    have l' : 2*(a:F) ≤ ((b+1:ℕ):F)+(p+1:ℕ) := by exact_mod_cast l
    have u' : ((b+1:ℕ):F)+(p+1:ℕ) ≤ 2*(a:F)+1 := by exact_mod_cast u
    exact ⟨div_nonneg (by linarith only [l']) sp.le,
      div_le_div_of_nonneg_right (by linarith only [u']) sp.le⟩
  have hz : x (b+1) ≤ 2*x a+137/1000 := by linarith only [mid.2,small,(abs_le.mp ma).1]
  have zlo : 2*x a-11/100 ≤ x (b+1) := by linarith only [mid.1,(abs_le.mp ma).2]
  obtain ⟨c,d,hu,sep,my,yl,mp⟩ := rounded pos small (step_boundary μ σ)
    (abs_le.mp ma).2 ht hz zlo
  refine rowDrop end0 rise fall hm hs std (by omega) hb ht hu sep hz
    (by linarith only [zlo]) my yl (pl _ _ _ ?_)
  have e : 2*x a+2/3-(x d+x c) = (2*(a:F)+2*σ/3 - ((d:F)+c))/σ := by
    unfold x boundary
    rw [show 2/3 = 2*σ/3/σ by rw [mul_div_right_comm,mul_div_cancel_right₀ _ sp.ne']]
    ring
  have z := sub_nonpos.mpr mp
  rw [e] at z
  apply sub_nonpos.mp
  simpa only [zero_mul] using (div_le_iff₀ sp).mp z

#print axioms rowDrop
#print axioms rounded
#print axioms farDrop
end TailData
