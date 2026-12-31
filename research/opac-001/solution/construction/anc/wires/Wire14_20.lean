import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_60 : Row := (2,[7, 3, 2, 1, 1],[([9, 1, 1, 1, 1, 1],3),([5, 3, 2, 1, 1, 1, 1],3),([7, 5, 1, 1],2),([6, 6, 2],0),([8, 2, 2, 1, 1],4)])
theorem end14_60_0 : signedWire false 14 (by simp [good]) 2 ([7, 3, 2, 1, 1],0)=([9, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_60_1 : signedWire false 14 (by simp [good]) 2 ([7, 3, 2, 1, 1],1)=([5, 3, 2, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_60_2 : signedWire false 14 (by simp [good]) 2 ([7, 3, 2, 1, 1],2)=([7, 5, 1, 1],2) := by decide +kernel
theorem end14_60_3 : signedWire false 14 (by simp [good]) 2 ([7, 3, 2, 1, 1],3)=([6, 6, 2],0) := by decide +kernel
theorem end14_60_4 : signedWire false 14 (by simp [good]) 2 ([7, 3, 2, 1, 1],4)=([8, 2, 2, 1, 1],4) := by decide +kernel
theorem true14_60 : rowTrue false 14 (by simp [good]) row14_60 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([7, 3, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_60_0,end14_60_1,end14_60_2,end14_60_3,end14_60_4,row14_60]
def row14_61 : Row := (2,[7, 2, 2, 2, 1],[([7, 5, 1, 1],1),([5, 2, 2, 2, 1, 1, 1],3),([3, 3, 3, 3, 2],0),([5, 2, 2, 2, 1, 1, 1],0),([2, 2, 2, 2, 2, 1, 1, 1, 1],1)])
theorem end14_61_0 : signedWire false 14 (by simp [good]) 2 ([7, 2, 2, 2, 1],0)=([7, 5, 1, 1],1) := by decide +kernel
theorem end14_61_1 : signedWire false 14 (by simp [good]) 2 ([7, 2, 2, 2, 1],1)=([5, 2, 2, 2, 1, 1, 1],3) := by decide +kernel
theorem end14_61_2 : signedWire false 14 (by simp [good]) 2 ([7, 2, 2, 2, 1],2)=([3, 3, 3, 3, 2],0) := by decide +kernel
theorem end14_61_3 : signedWire false 14 (by simp [good]) 2 ([7, 2, 2, 2, 1],3)=([5, 2, 2, 2, 1, 1, 1],0) := by decide +kernel
theorem end14_61_4 : signedWire false 14 (by simp [good]) 2 ([7, 2, 2, 2, 1],4)=([2, 2, 2, 2, 2, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_61 : rowTrue false 14 (by simp [good]) row14_61 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([7, 2, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_61_0,end14_61_1,end14_61_2,end14_61_3,end14_61_4,row14_61]
def row14_62 : Row := (2,[6, 6, 1, 1],[([6, 4, 4],3),([11, 2, 1],3),([7, 3, 2, 2],0),([6, 5, 3],3),([6, 4, 4],1)])
theorem end14_62_0 : signedWire false 14 (by simp [good]) 2 ([6, 6, 1, 1],0)=([6, 4, 4],3) := by decide +kernel
theorem end14_62_1 : signedWire false 14 (by simp [good]) 2 ([6, 6, 1, 1],1)=([11, 2, 1],3) := by decide +kernel
theorem end14_62_2 : signedWire false 14 (by simp [good]) 2 ([6, 6, 1, 1],2)=([7, 3, 2, 2],0) := by decide +kernel
theorem end14_62_3 : signedWire false 14 (by simp [good]) 2 ([6, 6, 1, 1],3)=([6, 5, 3],3) := by decide +kernel
theorem end14_62_4 : signedWire false 14 (by simp [good]) 2 ([6, 6, 1, 1],4)=([6, 4, 4],1) := by decide +kernel
theorem true14_62 : rowTrue false 14 (by simp [good]) row14_62 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([6, 6, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_62_0,end14_62_1,end14_62_2,end14_62_3,end14_62_4,row14_62]
#print axioms true14_62
end Logged
