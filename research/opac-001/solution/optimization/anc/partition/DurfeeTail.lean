import DurfeeGauss
import DurfeePartial

/-! Removing the denominator of the normalized forward tail.
The resulting numerator is an alternating sum of finite polynomials. -/
namespace OPAC.Durfee.PF

theorem clearFactors (d k : Nat) (f : Series) :
    clear d (factorsQ d k f)=clear (d+k) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change clear d (delta (d+k+1) (factorsQ d k f))=clear (d+k+1) f
    rw [←deltaClear,ih,clear]

theorem clearCZ (d m : Nat) : clear d (CZ d m) = clear (d+d) (DZ d m) :=
  clearFactors d d _

theorem clearRecT (d m : Nat) (n : Int) :
    clear d (TZ d m) n - clear d (TZ d (m+1)) (n-(d+1:Int)) =
    delta (d+d+1) (clear (d+d) (DZ d m)) n := by
  have h : (fun t => TZ d m t-TZ d (m+1) (t-↑(d+1:Nat))) =
      delta (d+d+1) (CZ d m) := by
    funext t
    simp only [delta,show t-↑(d+1:Nat)=t-(d+1:Int) by omega,
      show t-↑(d+d+1:Nat)=t-(2*d+1:Int) by omega,recT]
  have v := congrArg (clear d) h
  rw [clearSub,clearShift,←deltaClear,clearCZ] at v
  rw [show n-(d+1:Int)=n-↑(d+1:Nat) by omega]
  exact congrFun v n

theorem Wterms (d k : Nat) (h : k≤d) (m n : Int) :
    terms (W d) k m n - terms (W d) k (m+1) (n-(d+1:Int)) =
    delta (d+d+1) (terms (fun i => clear (d+d) (Y d i)) k m) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    specialize ih (by omega)
    have e := congrFun (Wdelta d (k+1) h) (n-↑(k+1:Nat)*m-tri k)
    simp only [terms,delta] at ih e ⊢
    rw [show n-(d+1:Int)-↑(k+1:Nat)*(m+1)-tri k =
        n-↑(k+1:Nat)*m-tri k-↑(d+1+(k+1):Nat) by
          simp only [Int.mul_add,Int.mul_one];omega,
        show n-↑(d+d+1:Nat)-↑(k+1:Nat)*m-tri k=
          n-↑(k+1:Nat)*m-tri k-↑(d+d+1:Nat) by omega]
    have z := congrArg (fun v => eps k * v) e
    simp only [Int.mul_sub] at z
    omega

theorem Tall (d : Nat) (p : 0<d) (m : Nat) (n : Int) :
    clear d (TZ d m) n=terms (W d) d m n := by
  suffices ∀ t : Nat, ∀ (m:Nat) (n:Int), n<t → clear d (TZ d m) n=terms (W d) d m n by
    exact this (n.toNat+1) m n (by omega)
  intro t
  induction t with
  | zero =>
    intro m n w
    rw [clearLow _ (lowT _ _) _ (by omega),termsLow _ _ (Wlow d) _ (by omega) _ (by omega)]
  | succ t ih =>
    intro m n w
    have e := clearRecT d m n
    have y : DZ d m=terms (Y d) d m := funext (Dall d p m)
    rw [y,clearTerms,←Wterms _ _ (by omega),ih (m+1) _ (by omega),
        Int.natCast_add,Int.natCast_one] at e
    omega

#print axioms Tall
end OPAC.Durfee.PF
