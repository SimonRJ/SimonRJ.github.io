import CrankWeights
namespace OPAC.Crank.Op
open Fibre
noncomputable section
/-- Coefficient agreement to depth k. -/
def agree (k : Nat) (f g : S) := ∀ n : Int, n≤k → ∀ i, f n i=g n i
theorem agree.atom {k : Nat} {f g : S} (h : agree k f g) (z q : Int) (pos : 0≤q) :
    agree k (Op.atom z q f) (Op.atom z q g) := by
  intro n hn i;unfold Op.atom;rw [h n hn,h (n-q) (by omega)]
theorem agree.prod {k : Nat} {f g : S} (h : agree k f g) (z : Int) (t : Nat) :
    agree k (E z t f) (E z t g) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.atom _ _ (by omega)

variable (p : Int)
def B (k : Nat) (d : Int) (m : Nat) : S := fun n i =>
  total (List.range (m+1)) fun u => W p u k (n-d*u) (i+u)

theorem Bstep (k : Nat) (d : Int) (m : Nat) (n i : Int) :
    B p k d (m+1) n i=B p k d m n i+W p (m+1) k (n-d*(m+1:Nat)) (i+(m+1:Nat)) := by
  simp only [B,total,List.range_succ (n:=m+1),List.map_append,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]

theorem Blow (k : Nat) (d : Int) (pd : 0≤d) (m : Nat) : low (B p k d m) := by
  induction m with
  | zero => intro n hn i;simpa [B] using (lowW p 0 k n hn i)
  | succ m ih =>
    intro n hn i
    have := Int.mul_nonneg pd (Int.natCast_nonneg (m+1))
    rw [Bstep,ih n hn,lowW _ _ _ (n-d*(m+1:Nat)) (by omega),Int.add_zero]

theorem Bperiod (k : Nat) (d : Int) (m : Nat) : periodic p (B p k d m) := by
  intro n i
  apply byTerms
  intro u _
  rw [show i-p+u=i+u-p by omega,perW]

/-- Finite q-binomial recurrence, including the last term. -/
theorem boundary (k : Nat) (d : Int) (m : Nat) (l : m≤k) (n i : Int) :
    atom (-1) d (B p k d m) n i - atom 0 (d+1) (B p k (d+1) m) n i =
      W p m k (n-(d+1)*(m+1:Nat)) (i+m) - W p m k (n-d*(m+1:Nat)) (i+(m+1:Nat)) := by
  induction m with
  | zero =>
    simp [atom,B,show i- -1=i+1 by omega];omega
  | succ m ih =>
    specialize ih (by omega)
    have a := congrFun (congrFun (Wchange p m k (by omega)) (n-d*(m+1:Nat))) (i+(m+1:Nat))
    unfold atom at a ih ⊢
    simp only [Bstep,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_one] at a ih ⊢
    simp only [Int.sub_zero,show i- -1=i+1 by omega] at a ih ⊢
    have r (x y : Int) : n-x-y=n-(y+x) := by omega
    have u : i+(m+1)-1=i+(m:Int) := by omega
    simp only [r,u] at a
    rw [show i+1+(m+1)=i+((m+1)+1) by omega,
      show n-d-(d*m+d)=n-(d*m+d+d) by omega,
      show n-(d+1)-(d*m+(m:Int)+(d+1))=n-(d*m+m+(d+1)+(d+1)) by omega]
    rw [show (m:Int)+1+(d*m+d)=d*m+m+(d+1) by omega] at a
    omega

theorem recurrence (k : Nat) (d : Int) (pd : 0<d) :
    agree k (atom (-1) d (B p k d k)) (atom 0 (d+1) (B p k (d+1) k)) := by
  intro n hn i
  have z := boundary p k d k (Nat.le_refl _) n i
  have a := Int.mul_nonneg (show 0≤d-1 by omega) (Int.natCast_nonneg (k+1))
  rw [Int.sub_mul,Int.one_mul] at a
  rw [Int.add_mul,Int.one_mul,lowW _ _ _ (n-(d*(k+1:Nat)+↑(k+1:Nat))) (by omega),
    lowW _ _ _ (n-d*(k+1:Nat)) (by omega)] at z
  omega

def C (k : Nat) := atom 0 1 (B p k 1 k)

theorem chain (k t : Nat) :
    agree k (E (-1) t (C p k)) (E 0 (t+1) (B p k (t+1:Nat) k)) := by
  induction t with
  | zero => intro n _ i;rfl
  | succ t ih =>
    intro n hn i
    rw [E,ih.atom _ _ (by omega) n hn i,swapAtom,
      (recurrence p k (t+1:Nat) (by omega)).prod 0 (t+1) n hn i,←swapAtom,
      ← Int.natCast_succ,←E]

theorem largeD (k : Nat) (m : Nat) :
    agree k (B p k (k+1:Nat) m) (W p 0 k) := by
  induction m with
  | zero => intro n _ i;simp [B]
  | succ m ih =>
    intro n hn i
    have t := Int.mul_nonneg (Int.natCast_nonneg (k+1)) (Int.natCast_nonneg m)
    rw [Bstep,ih n hn i,lowW _ _ _ (n-↑(k+1:Nat)*↑(m+1:Nat)) (by
          rw [Int.natCast_succ m,Int.mul_add,Int.mul_one];omega),Int.add_zero]

theorem generating (k : Nat) :
    agree k (E 1 k (E (-1) k (C p k))) (E 0 k (root p)) := by
  intro n hn i
  rw [((chain p k k).prod 1 k) n hn i,(((largeD p k k).prod 0 (k+1)).prod 1 k) n hn i,
    swapE,Wzero,E,atom]
  have a : low (root p) := by intro n hn i;rw [root,ite_eq_right (by omega)]
  rw [lowE _ _ a (n-(k+1:Nat)) (by omega),Int.sub_zero]

#print axioms generating
end
end OPAC.Crank.Op
