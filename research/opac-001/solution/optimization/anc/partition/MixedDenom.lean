import DissectDivide

/-! Stabilization, exact division and shifts of the one-variable series. -/
namespace OPAC.Dissect
noncomputable section

theorem quotient_regular (b a : Series) : regular (divide b a) := by
  intro n h;simp [divide,divStep,h]

theorem stableStep (b a : Series) (k l : Nat) (n : Int)
    (u : n<k) (v : n<l) (g : 0≤n) : divStep b a k n=divStep b a l n := by
  induction k generalizing l n with
  | zero => omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      simp only [divStep,ite_eq_right (show ¬n<0 by omega)]
      apply congrArg (fun x => a n-x)
      apply totalBy
      intro j h
      have := List.mem_range.mp h
      rw [ih l _ (by omega) (by omega) (by omega)]

theorem quotient_spec (b a : Series) (u : b 0=1) (ha : regular a) :
    conv b (divide b a)=a := by
  funext n
  by_cases h : n<0
  · rw [tailConv _ _ u,quotient_regular b a _ h,ha n h,show n.toNat=0 by omega]
    simp [total]
  have e : divide b a n = a n -
      total (List.range n.toNat) (fun j => b ((j:Int)+1)*divide b a (n-((j:Int)+1))) := by
    rw [divide];simp only [divStep,ite_eq_right h]
    apply congrArg (fun x => a n-x)
    apply totalBy
    intro j hj
    have := List.mem_range.mp hj
    rw [divide,stableStep b a n.toNat ((n-((j:Int)+1)).toNat+1) (n-((j:Int)+1))
      (by omega) (by omega) (by omega)]
  rw [tailConv _ _ u,e]
  omega

theorem extendRange (g : Nat → Int) (m M : Nat) (e : m≤M)
    (z : ∀ j, m≤j → g j=0) : total (List.range m) g=total (List.range M) g := by
  induction M with
  | zero => rw [show m=0 by omega]
  | succ N ih =>
    by_cases t : m≤N
    · rw [ih t,List.range_succ];simp [total,z N t]
    · rw [show m=N+1 by omega]

theorem slide (b f : Series) (d N : Int) (hf : regular f) (hd : regular (shiftS d f)) :
    conv b f (N-d) = conv b (shiftS d f) N := by
  unfold conv
  let M := N.toNat+(N-d).toNat+1
  rw [extendRange _ _ M (by unfold M;omega) (fun j h => by rw [hf _ (by omega)];simp)]
  rw [extendRange (fun j : Nat => b j*shiftS d f (N-j)) _ M (by unfold M;omega)
      (fun j h => by rw [hd _ (by omega)];simp)]
  apply totalBy
  intro x _
  rw [shiftS,show N-d-x=N-x-d by omega]

#print axioms quotient_regular
#print axioms quotient_spec
#print axioms slide
end
end OPAC.Dissect
