import Wire9_00
import Wire9_01
import Wire9_02
import Wire9_03
import Wire9_04
import Wire9_05
import Wire9_06
import Wire9_07
import Wire9_08
import Wire9_09
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def rows9 : List Row := [row9_0,row9_1,row9_2,row9_3,row9_4,row9_5,row9_6,row9_7,row9_8,row9_9,row9_10,row9_11,row9_12,row9_13,row9_14,row9_15,row9_16,row9_17,row9_18,row9_19,row9_20,row9_21,row9_22,row9_23,row9_24,row9_25,row9_26,row9_27,row9_28,row9_29]
/-- Every stored wire of size 9, in both directions, is the signed wire. -/
theorem agrees9 : Agrees false 9 (by simp [good]) tab9 := by
  apply assemble rows9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold rows9
  simp only [List.forall_mem_cons]
  exact ⟨true9_0,true9_1,true9_2,true9_3,true9_4,true9_5,true9_6,true9_7,true9_8,true9_9,true9_10,true9_11,true9_12,true9_13,true9_14,true9_15,true9_16,true9_17,true9_18,true9_19,true9_20,true9_21,true9_22,true9_23,true9_24,true9_25,true9_26,true9_27,true9_28,true9_29,by simp⟩
#print axioms agrees9
end Logged
