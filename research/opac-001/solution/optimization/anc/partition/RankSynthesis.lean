import RankCertificate
import RankStart
import DurfeeExpansion
import VariationInduction

namespace OPAC.Durfee.Start
open PF

def FivePartial := ∀ (m : Nat) (n : Int), clear 5 (TZ 5 m) n =
  g 1 (n-m) - g 2 (n-2*m-1) + g 3 (n-3*m-3) - g 4 (n-4*m-6) + g 5 (n-5*m-10)

def form (m : Int) := fun n => model 1 (n-m) - model 2 (n-2*m) + model 3 (n-3*m) -
  model 4 (n-4*m) + model 5 (n-5*m)
theorem lowForm (m : Nat) : low (form m) := by
  intro n h
  unfold form
  rw [neg 1 _ (by omega),neg 2 _ (by omega),neg 3 _ (by omega),neg 4 _ (by omega),
    neg 5 _ (by omega)]
  omega
theorem identify (pf : FivePartial) (m : Nat) :
    form m = fun n => 1440*TZ 5 m n := by
  have h : low (fun n => 1440*TZ 5 m n) := by
    intro n l;simp only [lowT 5 m n l,Int.mul_zero]
  apply clearEq (k:=5) (lowForm m) h
  unfold form
  rw [clearAdd,clearSub,clearAdd,clearSub,clearShift,clearShift,clearShift,clearShift,
    clearShift,clearConst]
  funext n
  dsimp only
  rw [pf m n,proof 1 (by decide) (by decide),proof 2 (by decide) (by decide),
    proof 3 (by decide) (by decide),proof 4 (by decide) (by decide),proof 5 (by decide) (by decide)]
  rw [show offset 1=0 from rfl,show offset 2=1 from rfl,show offset 3=3 from rfl,
    show offset 4=6 from rfl, show offset 5=10 from rfl,Int.sub_zero]
  omega
theorem synthesis (pf : FivePartial) : T5bound := by
  intro m n
  have h := lowerBound ((n:Int)-m) m (by omega)
  have e : sum5 ((n:Int)-m) m=form m n := by
    unfold sum5 form
    rw [show (n:Int)-m-m=n-2*m by omega,show (n:Int)-m-2*m=n-3*m by omega,
      show (n:Int)-m-3*m=n-4*m by omega,show (n:Int)-m-4*m=n-5*m by omega]
  rw [e,identify pf m] at h
  have q : target ((n:Int)-m) m = (if m=0 ∧ n=1 then (-1:Int) else if n=m then 1 else 0) := by
    unfold target;grind
  simp only [q] at h;unfold T;omega
#print axioms synthesis
end OPAC.Durfee.Start
