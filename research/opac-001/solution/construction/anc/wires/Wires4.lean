import Wire4_00
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def rows4 : List Row := [row4_0,row4_1,row4_2,row4_3,row4_4]
/-- Every stored wire of size 4, in both directions, is the signed wire. -/
theorem agrees4 : Agrees false 4 (by simp [good]) tab4 := by
  apply assemble rows4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold rows4
  simp only [List.forall_mem_cons]
  exact ⟨true4_0,true4_1,true4_2,true4_3,true4_4,by simp⟩
#print axioms agrees4
end Logged
