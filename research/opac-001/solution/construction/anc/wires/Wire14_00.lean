import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_0 : Row := (0,[12, 2],[([8, 6],0),([8, 6],3),([13, 1],0),([5, 2, 1, 1, 1, 1, 1, 1, 1],0),([5, 4, 3, 2],1)])
theorem end14_0_0 : signedWire false 14 (by simp [good]) 0 ([12, 2],0)=([8, 6],0) := by decide +kernel
theorem end14_0_1 : signedWire false 14 (by simp [good]) 0 ([12, 2],1)=([8, 6],3) := by decide +kernel
theorem end14_0_2 : signedWire false 14 (by simp [good]) 0 ([12, 2],2)=([13, 1],0) := by decide +kernel
theorem end14_0_3 : signedWire false 14 (by simp [good]) 0 ([12, 2],3)=([5, 2, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_0_4 : signedWire false 14 (by simp [good]) 0 ([12, 2],4)=([5, 4, 3, 2],1) := by decide +kernel
theorem true14_0 : rowTrue false 14 (by simp [good]) row14_0 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([12, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_0_0,end14_0_1,end14_0_2,end14_0_3,end14_0_4,row14_0]
def row14_1 : Row := (0,[10, 1, 1, 1, 1],[([5, 4, 3, 2],4),([8, 1, 1, 1, 1, 1, 1],3),([10, 2, 1, 1],0),([6, 4, 2, 1, 1],2),([9, 3, 2],1)])
theorem end14_1_0 : signedWire false 14 (by simp [good]) 0 ([10, 1, 1, 1, 1],0)=([5, 4, 3, 2],4) := by decide +kernel
theorem end14_1_1 : signedWire false 14 (by simp [good]) 0 ([10, 1, 1, 1, 1],1)=([8, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_1_2 : signedWire false 14 (by simp [good]) 0 ([10, 1, 1, 1, 1],2)=([10, 2, 1, 1],0) := by decide +kernel
theorem end14_1_3 : signedWire false 14 (by simp [good]) 0 ([10, 1, 1, 1, 1],3)=([6, 4, 2, 1, 1],2) := by decide +kernel
theorem end14_1_4 : signedWire false 14 (by simp [good]) 0 ([10, 1, 1, 1, 1],4)=([9, 3, 2],1) := by decide +kernel
theorem true14_1 : rowTrue false 14 (by simp [good]) row14_1 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([10, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_1_0,end14_1_1,end14_1_2,end14_1_3,end14_1_4,row14_1]
def row14_2 : Row := (0,[9, 3, 1, 1],[([4, 3, 2, 1, 1, 1, 1, 1],0),([7, 3, 1, 1, 1, 1],3),([9, 3, 2],0),([6, 3, 3, 1, 1],2),([7, 3, 1, 1, 1, 1],2)])
theorem end14_2_0 : signedWire false 14 (by simp [good]) 0 ([9, 3, 1, 1],0)=([4, 3, 2, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_2_1 : signedWire false 14 (by simp [good]) 0 ([9, 3, 1, 1],1)=([7, 3, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_2_2 : signedWire false 14 (by simp [good]) 0 ([9, 3, 1, 1],2)=([9, 3, 2],0) := by decide +kernel
theorem end14_2_3 : signedWire false 14 (by simp [good]) 0 ([9, 3, 1, 1],3)=([6, 3, 3, 1, 1],2) := by decide +kernel
theorem end14_2_4 : signedWire false 14 (by simp [good]) 0 ([9, 3, 1, 1],4)=([7, 3, 1, 1, 1, 1],2) := by decide +kernel
theorem true14_2 : rowTrue false 14 (by simp [good]) row14_2 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([9, 3, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_2_0,end14_2_1,end14_2_2,end14_2_3,end14_2_4,row14_2]
#print axioms true14_2
end Logged
