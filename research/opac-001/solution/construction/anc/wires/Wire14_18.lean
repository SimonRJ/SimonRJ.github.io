import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_54 : Row := (2,[11, 1, 1, 1],[([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2),([7, 3, 3, 1],3),([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4),([7, 5, 1, 1],4),([7, 3, 3, 1],1)])
theorem end14_54_0 : signedWire false 14 (by simp [good]) 2 ([11, 1, 1, 1],0)=([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_54_1 : signedWire false 14 (by simp [good]) 2 ([11, 1, 1, 1],1)=([7, 3, 3, 1],3) := by decide +kernel
theorem end14_54_2 : signedWire false 14 (by simp [good]) 2 ([11, 1, 1, 1],2)=([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_54_3 : signedWire false 14 (by simp [good]) 2 ([11, 1, 1, 1],3)=([7, 5, 1, 1],4) := by decide +kernel
theorem end14_54_4 : signedWire false 14 (by simp [good]) 2 ([11, 1, 1, 1],4)=([7, 3, 3, 1],1) := by decide +kernel
theorem true14_54 : rowTrue false 14 (by simp [good]) row14_54 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([11, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_54_0,end14_54_1,end14_54_2,end14_54_3,end14_54_4,row14_54]
def row14_55 : Row := (2,[10, 3, 1],[([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],0),([7, 3, 2, 2],3),([8, 3, 1, 1, 1],0),([4, 4, 2, 2, 1, 1],1),([3, 3, 3, 3, 2],1)])
theorem end14_55_0 : signedWire false 14 (by simp [good]) 2 ([10, 3, 1],0)=([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_55_1 : signedWire false 14 (by simp [good]) 2 ([10, 3, 1],1)=([7, 3, 2, 2],3) := by decide +kernel
theorem end14_55_2 : signedWire false 14 (by simp [good]) 2 ([10, 3, 1],2)=([8, 3, 1, 1, 1],0) := by decide +kernel
theorem end14_55_3 : signedWire false 14 (by simp [good]) 2 ([10, 3, 1],3)=([4, 4, 2, 2, 1, 1],1) := by decide +kernel
theorem end14_55_4 : signedWire false 14 (by simp [good]) 2 ([10, 3, 1],4)=([3, 3, 3, 3, 2],1) := by decide +kernel
theorem true14_55 : rowTrue false 14 (by simp [good]) row14_55 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([10, 3, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_55_0,end14_55_1,end14_55_2,end14_55_3,end14_55_4,row14_55]
def row14_56 : Row := (2,[10, 2, 2],[([11, 2, 1],2),([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3),([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],2),([9, 1, 1, 1, 1, 1],4),([6, 6, 2],4)])
theorem end14_56_0 : signedWire false 14 (by simp [good]) 2 ([10, 2, 2],0)=([11, 2, 1],2) := by decide +kernel
theorem end14_56_1 : signedWire false 14 (by simp [good]) 2 ([10, 2, 2],1)=([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_56_2 : signedWire false 14 (by simp [good]) 2 ([10, 2, 2],2)=([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_56_3 : signedWire false 14 (by simp [good]) 2 ([10, 2, 2],3)=([9, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_56_4 : signedWire false 14 (by simp [good]) 2 ([10, 2, 2],4)=([6, 6, 2],4) := by decide +kernel
theorem true14_56 : rowTrue false 14 (by simp [good]) row14_56 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([10, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_56_0,end14_56_1,end14_56_2,end14_56_3,end14_56_4,row14_56]
#print axioms true14_56
end Logged
