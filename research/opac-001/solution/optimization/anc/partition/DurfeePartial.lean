import DurfeeBoundary

/-! Partial fractions for all positive Durfee sizes.
The recurrence in rank holds off the boundary by cancellation of two
factors per summand. The telescoping identity handles rank zero. -/
namespace OPAC.Durfee.PF

def lap (d : Nat) (u : Int → Series) (m n : Int) : Int :=
  u m n-u (m-1) (n-d)-u (m+1) (n-d)+u m (n-2*d)

theorem lapTerms (d k : Nat) (h : k≤d) (u : Nat → Series) (m n : Int) :
    lap d (terms u k) m n = terms (fun i => delta (d-i) (delta (d+i) (u i))) k m n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    specialize ih (by omega)
    simp only [lap,terms,delta] at ih ⊢
    let p := n-↑(k+1:Nat)*m-tri k
    have a : n-d-↑(k+1:Nat)*(m-1)-tri k=p-↑(d-(k+1):Nat) := by
      simp only [p,Int.mul_sub,Int.mul_one];omega
    have b : n-d-↑(k+1:Nat)*(m+1)-tri k=p-↑(d+(k+1):Nat) := by
      simp only [p,Int.mul_add,Int.mul_one];omega
    have c : n-2*d-↑(k+1:Nat)*m-tri k=p-↑(d-(k+1):Nat)-↑(d+(k+1):Nat) := by unfold p;omega
    rw [a,b,c]
    simp only [Int.mul_sub,p]
    omega

theorem lapY (d : Nat) (m n : Int) :
    lap (d+1) (terms (Y (d+1)) (d+1)) m n = terms (Y d) d m n := by
  rw [lapTerms _ _ (by omega),terms]
  have z := termsCongr (u:=fun i => delta (d+1-i) (delta (d+1+i) (Y (d+1) i)))
    (v:=Y d) d (fun i _ e => Ydown _ i e) m
  simp only [z,Nat.sub_self,deltaZero,Int.mul_zero,Int.add_zero]

theorem dStepPF (d m : Nat) (n : Int)
    (e : ∀ (m : Nat) (n : Int), DZ d m n = terms (Y d) d m n +
      (if m=0 then boundary (d+1) (d+1) (n-d) else 0)) :
    DZ d m n = terms (Y (d+1)) (d+1) m n -
      (if m=0 then -terms (Y (d+1)) (d+1) 0 (n-(d+1:Int))
       else terms (Y (d+1)) (d+1) (↑(m-1:Nat)) (n-(d+1:Int))) -
      terms (Y (d+1)) (d+1) (↑(m+1:Nat)) (n-(d+1:Int)) +
      terms (Y (d+1)) (d+1) m (n-2*(d+1:Int)) := by
  rw [e,←lapY]
  simp only [lap,Int.natCast_add,Int.natCast_one]
  by_cases z : m=0
  · subst m
    simp only [ite_true,boundary,Int.natCast_zero,Int.zero_sub,show n-d-1=n-(d+1:Int) by omega]
    omega
  · rw [ite_eq_right z,ite_eq_right z,show (m:Int)-1=↑(m-1:Nat) by omega,Int.add_zero]

theorem Dall (d : Nat) (p : 0<d) (m : Nat) (n : Int) :
    DZ d m n=terms (Y d) d m n := by
  induction d generalizing m n with
  | zero => omega
  | succ d ih =>
    have e : ∀ (m : Nat) (n : Int), DZ d m n = terms (Y d) d m n +
      (if m=0 then boundary (d+1) (d+1) (n-d) else 0) := by
      intro m n
      by_cases z : d=0
      · subst d
        rw [zeroD,boundaryOne]
        simp only [terms,unit,Int.natCast_zero,Int.sub_zero]
        split <;> split <;> simp_all
      · rw [ih (by omega),boundaryZero _ (by omega)]
        simp
    suffices ∀ t : Nat, ∀ (m:Nat) (n:Int), n<t → DZ (d+1) m n=terms (Y (d+1)) (d+1) m n by
      exact this (n.toNat+1) m n (by omega)
    intro t
    induction t with
    | zero =>
      intro m n w
      rw [lowD _ _ _ (by omega),termsLow _ _ (Ylow _) _ (by omega) _ (by omega)]
    | succ t ind =>
      intro m n w
      have r := recD d m n
      rw [ind 0 (n-(d+1:Int)) (by omega),ind (m-1) (n-(d+1:Int)) (by omega),
        ind (m+1) (n-(d+1:Int)) (by omega),ind m (n-2*(d+1:Int)) (by omega)] at r
      have z := dStepPF d m n e
      simp only [Int.natCast_zero] at r
      omega

#print axioms Dall
end OPAC.Durfee.PF
