import Recorded
namespace Logged
def allConnected (t : Table) := (List.range t.p).all fun r => valid t r && connected t r
set_option maxRecDepth 30000
set_option maxHeartbeats 40000000
theorem networks :
    allConnected tab4=true ∧ allConnected tab5=true ∧ allConnected tab9=true ∧
    allConnected tab14=true ∧ allConnected tab19=true ∧ allConnected tab24=true := by decide +kernel
#print axioms networks
end Logged
