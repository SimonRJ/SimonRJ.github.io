import TailPeriods

/-! To certify an exact periodic formula, check the finite initial
segment after applying the denominator. Beyond this segment every
shifted argument is nonnegative, so periodic annihilation applies. -/
namespace OPAC.Durfee.PF

def scaled : Int := 43893964800

def depth : Nat → Nat
| 0 => 0
| k+1 => depth k + k+1

theorem clearLocal {k : Nat} {f g : Series} {n : Int} (h : ∀ z : Int,
    n-depth k≤z → z≤n → f z=g z) : clear k f n=clear k g n := by
  induction k generalizing n with
  | zero => exact h n (by simp [depth]) (by omega)
  | succ k ih =>
    rw [depth] at h
    rw [clear,clear,delta,delta,ih (n:=n) (by intro z a b;exact h z (by omega) b),
      ih (n:=n-↑(k+1:Nat)) (by intro z a b;exact h z (by omega) (by omega))]

theorem clearLocalLt {k : Nat} {f g : Series} {n : Int}
    (h : ∀ z, z<n → f z=g z) : ∀ z, z<n → clear k f z=clear k g z := by
  intro z t
  exact clearLocal (by intro w _ r;exact h _ (by omega))

theorem clearLead {k : Nat} {f g : Series} {n : Int} (h : ∀ z, z<n → f z=g z) :
    clear k f n-clear k g n = f n-g n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clear,clear,delta,delta,clearLocalLt h (n-↑(k+1:Nat)) (by omega)]
    omega

theorem clearScale (k : Nat) (f : Series) :
    clear k (fun n => scaled*f n)=(fun n => scaled*clear k f n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext n
    simp only [clear,ih,delta,Int.mul_sub]

def cut (s : Blocks) : Series := fun n => if n<0 then 0 else quasi s n

def skip : Nat → Series → Series
| 0,f => f
| d+1,f => fun n => if n<0 then 0 else delta (d+1) (skip d f) n

theorem skipEq (d : Nat) {f : Series} (u : low f) : skip d f=clear d f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext n
    rw [skip,ih,clear]
    dsimp only
    split
    · exact (deltaLow _ (clearLow d u) _ (by assumption)).symm
    · rfl

def check (d i : Nat) (s : Blocks) :=
  let a := d-i
  let b := d+i
  inRange a b s && ((List.range (2*i+1)).all fun k =>
    decide (skip a (skip b (cut s)) k=scaled*delta i (delta i unit) k)) &&
    ((List.range (depth a+depth b)).all fun k =>
      decide ((2*(i:Int)<(depth a:Int)+depth b-(k+1)) → quasi s (-(k+1:Int))=0))

theorem exactOfCheck {d i : Nat} {s : Blocks} (h : check d i s=true) (n : Int) :
    scaled*Y d i n=cut s n := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  let a := d-i
  let b := d+i
  let f := fun z => scaled*Y d i z
  have same (z : Int) (u : 0≤z) : clear a (clear b f) z=clear a (clear b (cut s)) z := by
    have g : clear a (clear b f) z=scaled*delta i (delta i unit) z := by
      unfold a b f
      simp only [clearScale,Yclear]
    rw [g]
    by_cases t : z.toNat<2*i+1
    · have w : low (cut s) := by intro x r;rw [cut,ite_eq_left r]
      have r := h.1.2 z.toNat t
      rw [skipEq _ w,skipEq _ (clearLow _ w),Int.toNat_of_nonneg u] at r
      exact r.symm
    have q : clear a (clear b (cut s)) z=clear a (clear b (quasi s)) z := by
      apply clearLocal
      intro r r₁ r₂
      apply clearLocal
      intro x x₁ x₂
      rw [cut]
      split
      · have : depth a=depth (d-i) := rfl
        have : depth b=depth (d+i) := rfl
        have r := h.2 (-x-1).toNat (by omega) (by omega)
        rw [show -(↑(-x-1).toNat+1:Int)=x by omega] at r
        exact r.symm
      · rfl
    rw [q,killQuasi a b s h.1.1 z]
    simp only [delta,unit,ite_eq_right (show ¬z=0 by omega),
      ite_eq_right (show ¬z-i=0 by omega),ite_eq_right (show ¬z-i-i=0 by omega)]
    omega
  suffices ∀ t : Nat, ∀ z : Int, z<t → f z=cut s z from this (n.toNat+1) n (by omega)
  intro t
  induction t with
  | zero =>
    intro z u
    have h' : z<0 := by omega
    rw [show f z=scaled*Y d i z from rfl,Ylow d i z h',Int.mul_zero,cut,ite_eq_left h']
  | succ t ih =>
    intro z v
    by_cases l : z<t
    · exact ih z l
    have e : ∀ r, r<z → f r=cut s r := by intro r a;exact ih r (by omega)
    have q := clearLead (k:=a) (clearLocalLt (k:=b) e)
    rw [same z (by omega),clearLead e] at q
    omega

#print axioms exactOfCheck
end OPAC.Durfee.PF
