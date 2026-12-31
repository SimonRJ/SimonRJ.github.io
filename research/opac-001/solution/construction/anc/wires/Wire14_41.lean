import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_123 : Row := (4,[5, 3, 2, 2, 1, 1],[([7, 7],4),([3, 3, 2, 2, 1, 1, 1, 1],3),([9, 3, 1, 1],1),([4, 4, 4, 2],1),([3, 2, 2, 2, 2, 1, 1, 1],4)])
theorem end14_123_0 : signedWire false 14 (by simp [good]) 4 ([5, 3, 2, 2, 1, 1],0)=([7, 7],4) := by decide +kernel
theorem end14_123_1 : signedWire false 14 (by simp [good]) 4 ([5, 3, 2, 2, 1, 1],1)=([3, 3, 2, 2, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_123_2 : signedWire false 14 (by simp [good]) 4 ([5, 3, 2, 2, 1, 1],2)=([9, 3, 1, 1],1) := by decide +kernel
theorem end14_123_3 : signedWire false 14 (by simp [good]) 4 ([5, 3, 2, 2, 1, 1],3)=([4, 4, 4, 2],1) := by decide +kernel
theorem end14_123_4 : signedWire false 14 (by simp [good]) 4 ([5, 3, 2, 2, 1, 1],4)=([3, 2, 2, 2, 2, 1, 1, 1],4) := by decide +kernel
theorem true14_123 : rowTrue false 14 (by simp [good]) row14_123 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([5, 3, 2, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_123_0,end14_123_1,end14_123_2,end14_123_3,end14_123_4,row14_123]
def row14_124 : Row := (4,[5, 2, 2, 2, 2, 1],[([5, 4, 2, 2, 1],0),([3, 2, 2, 2, 2, 1, 1, 1],3),([9, 2, 2, 1],1),([4, 4, 4, 2],0),([5, 3, 3, 2, 1],0)])
theorem end14_124_0 : signedWire false 14 (by simp [good]) 4 ([5, 2, 2, 2, 2, 1],0)=([5, 4, 2, 2, 1],0) := by decide +kernel
theorem end14_124_1 : signedWire false 14 (by simp [good]) 4 ([5, 2, 2, 2, 2, 1],1)=([3, 2, 2, 2, 2, 1, 1, 1],3) := by decide +kernel
theorem end14_124_2 : signedWire false 14 (by simp [good]) 4 ([5, 2, 2, 2, 2, 1],2)=([9, 2, 2, 1],1) := by decide +kernel
theorem end14_124_3 : signedWire false 14 (by simp [good]) 4 ([5, 2, 2, 2, 2, 1],3)=([4, 4, 4, 2],0) := by decide +kernel
theorem end14_124_4 : signedWire false 14 (by simp [good]) 4 ([5, 2, 2, 2, 2, 1],4)=([5, 3, 3, 2, 1],0) := by decide +kernel
theorem true14_124 : rowTrue false 14 (by simp [good]) row14_124 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([5, 2, 2, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_124_0,end14_124_1,end14_124_2,end14_124_3,end14_124_4,row14_124]
def row14_125 : Row := (4,[4, 4, 4, 1, 1],[([8, 5, 1],0),([2, 2, 2, 2, 2, 2, 2],1),([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],1),([6, 2, 2, 2, 1, 1],0),([6, 2, 2, 2, 1, 1],2)])
theorem end14_125_0 : signedWire false 14 (by simp [good]) 4 ([4, 4, 4, 1, 1],0)=([8, 5, 1],0) := by decide +kernel
theorem end14_125_1 : signedWire false 14 (by simp [good]) 4 ([4, 4, 4, 1, 1],1)=([2, 2, 2, 2, 2, 2, 2],1) := by decide +kernel
theorem end14_125_2 : signedWire false 14 (by simp [good]) 4 ([4, 4, 4, 1, 1],2)=([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_125_3 : signedWire false 14 (by simp [good]) 4 ([4, 4, 4, 1, 1],3)=([6, 2, 2, 2, 1, 1],0) := by decide +kernel
theorem end14_125_4 : signedWire false 14 (by simp [good]) 4 ([4, 4, 4, 1, 1],4)=([6, 2, 2, 2, 1, 1],2) := by decide +kernel
theorem true14_125 : rowTrue false 14 (by simp [good]) row14_125 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([4, 4, 4, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_125_0,end14_125_1,end14_125_2,end14_125_3,end14_125_4,row14_125]
#print axioms true14_125
end Logged
