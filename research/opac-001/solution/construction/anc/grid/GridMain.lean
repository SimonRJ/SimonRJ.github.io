import AllSteps
import PureBalance
namespace OPAC.Grid
theorem totals {p n : Nat} (h : Prog p n) : EqualTotals p n :=
  fun r t => pureBalance h r t

theorem direct {p n : Nat} (h : Prog p n) : Laws p n :=
  fromTotals (by unfold Prog at h;omega) (totals h)

theorem OPAC5 (k : Nat) : Laws 5 (5*k+4) :=
  direct (.inl ⟨rfl,by omega⟩)
theorem OPAC7 (k : Nat) : Laws 7 (7*k+5) :=
  direct (.inr ⟨rfl,by omega⟩)

theorem between {p n : Nat} (h : Prog p n) (r t : Int) (x : Shape) (v : validInput p n r x) :
    validInput p n t (transport p n r t x) ∧ transport p n t r (transport p n r t x)=x :=
  transfer (by unfold Prog at h;omega) (totals h r t) v
#print axioms OPAC5
#print axioms OPAC7
#print axioms between
end OPAC.Grid
