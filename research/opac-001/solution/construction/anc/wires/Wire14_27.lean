import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_81 : Row := (3,[14],[([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2),([11, 3],3),([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4),([7, 4, 3],2),([4, 3, 3, 3, 1],1)])
theorem end14_81_0 : signedWire false 14 (by simp [good]) 3 ([14],0)=([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_81_1 : signedWire false 14 (by simp [good]) 3 ([14],1)=([11, 3],3) := by decide +kernel
theorem end14_81_2 : signedWire false 14 (by simp [good]) 3 ([14],2)=([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_81_3 : signedWire false 14 (by simp [good]) 3 ([14],3)=([7, 4, 3],2) := by decide +kernel
theorem end14_81_4 : signedWire false 14 (by simp [good]) 3 ([14],4)=([4, 3, 3, 3, 1],1) := by decide +kernel
theorem true14_81 : rowTrue false 14 (by simp [good]) row14_81 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([14],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_81_0,end14_81_1,end14_81_2,end14_81_3,end14_81_4,row14_81]
def row14_82 : Row := (3,[11, 2, 1],[([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],2),([7, 6, 1],3),([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],4),([5, 3, 2, 2, 1, 1],0),([8, 4, 1, 1],1)])
theorem end14_82_0 : signedWire false 14 (by simp [good]) 3 ([11, 2, 1],0)=([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_82_1 : signedWire false 14 (by simp [good]) 3 ([11, 2, 1],1)=([7, 6, 1],3) := by decide +kernel
theorem end14_82_2 : signedWire false 14 (by simp [good]) 3 ([11, 2, 1],2)=([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_82_3 : signedWire false 14 (by simp [good]) 3 ([11, 2, 1],3)=([5, 3, 2, 2, 1, 1],0) := by decide +kernel
theorem end14_82_4 : signedWire false 14 (by simp [good]) 3 ([11, 2, 1],4)=([8, 4, 1, 1],1) := by decide +kernel
theorem true14_82 : rowTrue false 14 (by simp [good]) row14_82 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([11, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_82_0,end14_82_1,end14_82_2,end14_82_3,end14_82_4,row14_82]
def row14_83 : Row := (3,[10, 4],[([11, 3],4),([11, 3],2),([7, 4, 3],4),([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0),([7, 4, 3],1)])
theorem end14_83_0 : signedWire false 14 (by simp [good]) 3 ([10, 4],0)=([11, 3],4) := by decide +kernel
theorem end14_83_1 : signedWire false 14 (by simp [good]) 3 ([10, 4],1)=([11, 3],2) := by decide +kernel
theorem end14_83_2 : signedWire false 14 (by simp [good]) 3 ([10, 4],2)=([7, 4, 3],4) := by decide +kernel
theorem end14_83_3 : signedWire false 14 (by simp [good]) 3 ([10, 4],3)=([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_83_4 : signedWire false 14 (by simp [good]) 3 ([10, 4],4)=([7, 4, 3],1) := by decide +kernel
theorem true14_83 : rowTrue false 14 (by simp [good]) row14_83 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([10, 4],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_83_0,end14_83_1,end14_83_2,end14_83_3,end14_83_4,row14_83]
#print axioms true14_83
end Logged
