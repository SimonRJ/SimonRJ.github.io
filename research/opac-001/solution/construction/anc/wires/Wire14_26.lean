import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_78 : Row := (2,[3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],[([10, 4],0),([4, 3, 2, 2, 2, 1],3),([10, 4],1),([5, 4, 1, 1, 1, 1, 1],1),([11, 2, 1],0)])
theorem end14_78_0 : signedWire false 14 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],0)=([10, 4],0) := by decide +kernel
theorem end14_78_1 : signedWire false 14 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],1)=([4, 3, 2, 2, 2, 1],3) := by decide +kernel
theorem end14_78_2 : signedWire false 14 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)=([10, 4],1) := by decide +kernel
theorem end14_78_3 : signedWire false 14 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],3)=([5, 4, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_78_4 : signedWire false 14 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],4)=([11, 2, 1],0) := by decide +kernel
theorem true14_78 : rowTrue false 14 (by simp [good]) row14_78 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_78_0,end14_78_1,end14_78_2,end14_78_3,end14_78_4,row14_78]
def row14_79 : Row := (2,[2, 2, 2, 2, 1, 1, 1, 1, 1, 1],[([10, 4],2),([3, 3, 3, 3, 2],3),([8, 2, 2, 1, 1],0),([14],4),([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],2)])
theorem end14_79_0 : signedWire false 14 (by simp [good]) 2 ([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],0)=([10, 4],2) := by decide +kernel
theorem end14_79_1 : signedWire false 14 (by simp [good]) 2 ([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],1)=([3, 3, 3, 3, 2],3) := by decide +kernel
theorem end14_79_2 : signedWire false 14 (by simp [good]) 2 ([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],2)=([8, 2, 2, 1, 1],0) := by decide +kernel
theorem end14_79_3 : signedWire false 14 (by simp [good]) 2 ([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],3)=([14],4) := by decide +kernel
theorem end14_79_4 : signedWire false 14 (by simp [good]) 2 ([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],4)=([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem true14_79 : rowTrue false 14 (by simp [good]) row14_79 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_79_0,end14_79_1,end14_79_2,end14_79_3,end14_79_4,row14_79]
def row14_80 : Row := (2,[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],[([14],2),([14],3),([6, 2, 1, 1, 1, 1, 1, 1],0),([4, 2, 2, 2, 2, 2],1),([14],0)])
theorem end14_80_0 : signedWire false 14 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0)=([14],2) := by decide +kernel
theorem end14_80_1 : signedWire false 14 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1)=([14],3) := by decide +kernel
theorem end14_80_2 : signedWire false 14 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)=([6, 2, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_80_3 : signedWire false 14 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3)=([4, 2, 2, 2, 2, 2],1) := by decide +kernel
theorem end14_80_4 : signedWire false 14 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4)=([14],0) := by decide +kernel
theorem true14_80 : rowTrue false 14 (by simp [good]) row14_80 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_80_0,end14_80_1,end14_80_2,end14_80_3,end14_80_4,row14_80]
#print axioms true14_80
end Logged
