import SweepReport
import Progress8908
namespace Logged.Strict
theorem current : (extended ++ added).length = 8908 ∧ ((extended ++ added).map address).Nodup ∧ (∀ z ∈ extended ++ added, BothWays z) ∧ (pending (extended ++ added)).length = 1515 :=  countVerified aggregate
#print axioms current
end Logged.Strict
