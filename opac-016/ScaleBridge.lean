import CoreStep
import GridCheck

/-! The real-coordinate argument for both tails. The distributions may be
presented as unnormalised integer rows. The mean and scale use an ordered
field. In Shape the only numerical tests are a two-height comparison (C)
and a remote comparison at t at least 19/10. -/
namespace ScaleBridge
open OPAC016 FromCore CoreStep
set_option maxHeartbeats 1400000

def raw (h : ZSeq) : ZSeq := fun i => h i + h (i-1)

def Side (v : ZSeq) (p : ℤ) :=
  (∀ i, i ≤ p → v (i-1) ≤ v i) ∧
  (∀ i, p+1 < i → v i ≤ v (i-1))

theorem falls_of_steps (f : ZSeq) (p : ℤ) (h : ∀ i, p < i → f i ≤ f (i-1)) :
    Split.Falls f p := by
  intro i j hi hj
  have t : ∀ k : ℕ, f (i+k) ≤ f i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have a := h (i+(k+1:ℕ)) (by omega)
      rw [show i+((k+1:ℕ):ℤ)-1=i+k by omega] at a
      exact a.trans ih
  have z := t (j-i).toNat
  rwa [show i+((j-i).toNat:ℤ)=j by omega] at z

theorem Side.falls {f : ZSeq} {p : ℤ} (h : Side f p) : Split.Falls f (p+1) :=
  falls_of_steps _ _ h.2

structure Peak (f : ZSeq) (p : ℤ) : Prop where
  nn : ∀ i, 0 ≤ f i
  left : ∀ i, i ≤ p → 0 ≤ diff f i
  right : ∀ i, p < i → diff f i ≤ 0

theorem peak {f : ZSeq} {p : ℤ} (h : Core f p) : Peak f p :=
  ⟨h.nn,h.left,h.right⟩

theorem Peak.flip {f : ZSeq} {p : ℤ} (h : Peak f p) (d : ℤ) : Peak (rev d f) (d-p) := by
  refine ⟨fun i => h.nn (d-i), ?_, ?_⟩
  · intro i hi
    have t := reflectDiff d f (d+1-i)
    rw [show d+1-(d+1-i)=i by omega] at t
    have e := h.right (d+1-i) (by omega)
    omega
  · intro i hi
    have t := reflectDiff d f (d+1-i)
    rw [show d+1-(d+1-i)=i by omega] at t
    have e := h.left (d+1-i) (by omega)
    omega

theorem raw_side {h : ZSeq} {p : ℤ} (z : Peak h p) : Side (raw h) p := by
  constructor
  · intro i hi
    have a := z.left i hi
    have b := z.left (i-1) (by omega)
    unfold raw;unfold diff at a b;omega
  intro i hi
  have a := z.right i (by omega)
  have b := z.right (i-1) (by omega)
  unfold raw;unfold diff at a b;omega

theorem raw_choice {h : ZSeq} {p : ℤ} (z : Peak h p) :
    ∃ q, (q=p ∨ q=p+1) ∧ Side (raw h) q ∧ Split.Falls (raw h) q := by
  have a := raw_side z
  rcases le_total (raw h (p+1)) (raw h p) with l|r
  · refine ⟨p,Or.inl rfl,a,falls_of_steps _ _ ?_⟩
    intro i hi
    by_cases b : i=p+1
    · rwa [b,show p+1-1=p by omega]
    exact a.2 _ (by omega)
  refine ⟨p+1,Or.inr rfl,⟨?_,fun i hi => a.2 i (by omega)⟩,a.falls⟩
  intro i hi
  by_cases b : i=p+1
  · rwa [b,show p+1-1=p by omega]
  exact a.1 _ (by omega)

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Shape (v : ZSeq) (μ σ : F) : Prop where
  wide : 38 ≤ σ
  anchor : ∃ l h : ℤ,
    (l:F) ≥ μ+192/100*σ ∧ l ≤ h ∧ (h:F) ≤ μ+258/100*σ ∧ 2*v h ≤ v l
  remote : ∀ p D : ℤ, 0 ≤ p → 0 ≤ D → Side v p →
    |(p:F)+1/2-μ| ≤ 11/100*σ →
    19/10*σ ≤ (p:F)+↑((D+1)/2:ℤ)+1/2-μ →
    2*v (p+D+1) ≤ v (p+(D+1)/2+1)

theorem Shape.drop {v : ZSeq} {μ σ : F} (h : Shape v μ σ) (p D : ℤ)
    (hp : 0 ≤ p) (hd : 0 ≤ D) (s : Side v p)
    (center : |(p:F)+1/2-μ| ≤ 11/100*σ)
    (far : μ+258/100*σ ≤ ↑(p+D+1)) :
    2*v (p+D+1) ≤ v (p+(D+1)/2+1) := by
  by_cases t : 19/10*σ ≤ (p:F)+↑((D+1)/2:ℤ)+1/2-μ
  · exact h.remote p D hp hd s center t
  obtain ⟨l,k,a,lk,b,c⟩ := h.anchor
  have near : p+(D+1)/2+1 ≤ l := by
    apply (Int.cast_le (R:=F)).mp
    rw [Int.cast_add,Int.cast_one,Int.cast_add]
    linarith only [a,t,h.wide]
  have r : k ≤ p+D+1 := (Int.cast_le (R:=F)).mp (b.trans far)
  have x := s.falls _ _ (show p+1 ≤ k by omega) r
  have y := s.falls _ _ (show p+1 ≤ p+(D+1)/2+1 by omega) near
  omega

theorem arithmetic (a b s : F) (sp : 0 ≤ s) (v : s^2 = a^2+b^2) :
    258*a+9*b ≤ 260*s := by
  by_contra! bad
  have sq := pow_lt_pow_left₀ bad (show 0 ≤ 260*s by positivity) (by decide : 2 ≠ 0)
  linarith only [sq,v,sq_nonneg (9*a-258*b),sq_nonneg a,sq_nonneg b]

/-- Splitting at the midpoint of the gap gives simultaneous density drops.
The first row is a hook row. The second is a raw row. -/
theorem split (f g : ZSeq) (p q i : ℤ) (a b s μ ν : F)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (pf : Peak f p) (qg : Peak g q)
    (cf : |(p:F)+1/2-μ| ≤ 6/100*a+1/2)
    (cg : |(q:F)+1/2-ν| ≤ 6/100*b+1/2)
    (fs : Shape (raw f) μ a) (gs : Shape (raw g) ν b)
    (sp : 0 ≤ s) (v : s^2=a^2+b^2) (far : 26*s ≤ 10*((i:F)-μ-ν)) :
    SplitAt (Split.product f (raw g)) i := by
  obtain ⟨q',rel,side,down⟩ := raw_choice qg
  obtain ⟨l,r⟩ := abs_le.mp cf
  obtain ⟨t,u⟩ := abs_le.mp cg
  have af := fs.wide
  have ag := gs.wide
  have center : |(p:F)+1/2-μ| ≤ 11/100*a := by rw [abs_le];constructor <;> linarith
  have center' : |(q':F)+1/2-ν| ≤ 11/100*b := by
    rcases rel with e|e <;> rw [e,abs_le] <;> push_cast <;> constructor <;> linarith
  have small : (q':F) ≤ ν+9/100*b := by
    rcases rel with e|e <;> rw [e] <;> push_cast <;> linarith
  have c := arithmetic a b s sp v
  have e := arithmetic b a s sp (v.trans (add_comm _ _))
  have lt : p+q'<i := by
    apply (Int.cast_lt (R:=F)).mp
    rw [Int.cast_add]
    linarith only [c,small,far,af,r]
  let D := i-1-p-q'
  have d : 0 ≤ D := by unfold D; omega
  have ep : p+D+1=i-q' := by unfold D;omega
  have eq : q'+D+1=i-p := by unfold D;omega
  have one := fs.drop p D hp d (raw_side pf) center (by
    rw [ep,Int.cast_sub];linarith only [c,small,far])
  have two := gs.drop q' D (by omega) d side center' (by
    rw [eq,Int.cast_sub];linarith only [e,r,far,af])
  have downF : Split.Falls f p := falls_of_steps _ _ fun k hk =>
    sub_nonpos.mp (pf.right k hk)
  refine ⟨f,raw g,p,q',rfl,hp,by omega,lt,pf.nn,
    fun k => add_nonneg (qg.nn _) (qg.nn _),downF,down,?_,?_⟩
  · have a₂ := downF (p+D) (p+D+1) (by omega) (by omega)
    have a₃ := downF (p+(D+1)/2) (p+(D+1)/2+1) (by omega) (by omega)
    unfold raw at one
    rw [show p+D+1-1=p+D by omega, show p+(D+1)/2+1-1=p+(D+1)/2 by omega] at one
    rw [←ep,show i-p-q'=D+1 by omega]
    omega
  have a₃ := down (q'+(D+1)/2) (q'+(D+1)/2+1) (by omega) (by omega)
  rw [eq] at two
  rw [show i-p-q'=D+1 by omega]
  omega

#print axioms raw_choice
#print axioms Shape.drop
#print axioms arithmetic
#print axioms split
end ScaleBridge
