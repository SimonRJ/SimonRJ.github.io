import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_129 : Row := (4,[4, 3, 3, 2, 2],[([3, 2, 2, 2, 2, 1, 1, 1],0),([5, 3, 2, 2, 2],2),([8, 4, 2],1),([5, 3, 2, 2, 2],4),([6, 4, 1, 1, 1, 1],2)])
theorem end14_129_0 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 2, 2],0)=([3, 2, 2, 2, 2, 1, 1, 1],0) := by decide +kernel
theorem end14_129_1 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 2, 2],1)=([5, 3, 2, 2, 2],2) := by decide +kernel
theorem end14_129_2 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 2, 2],2)=([8, 4, 2],1) := by decide +kernel
theorem end14_129_3 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 2, 2],3)=([5, 3, 2, 2, 2],4) := by decide +kernel
theorem end14_129_4 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 2, 2],4)=([6, 4, 1, 1, 1, 1],2) := by decide +kernel
theorem true14_129 : rowTrue false 14 (by simp [good]) row14_129 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_129_0,end14_129_1,end14_129_2,end14_129_3,end14_129_4,row14_129]
def row14_130 : Row := (4,[4, 2, 1, 1, 1, 1, 1, 1, 1, 1],[([7, 2, 1, 1, 1, 1, 1],2),([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3),([12, 2],1),([7, 2, 1, 1, 1, 1, 1],4),([4, 3, 1, 1, 1, 1, 1, 1, 1],0)])
theorem end14_130_0 : signedWire false 14 (by simp [good]) 4 ([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],0)=([7, 2, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_130_1 : signedWire false 14 (by simp [good]) 4 ([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],1)=([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_130_2 : signedWire false 14 (by simp [good]) 4 ([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],2)=([12, 2],1) := by decide +kernel
theorem end14_130_3 : signedWire false 14 (by simp [good]) 4 ([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],3)=([7, 2, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_130_4 : signedWire false 14 (by simp [good]) 4 ([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],4)=([4, 3, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_130 : rowTrue false 14 (by simp [good]) row14_130 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_130_0,end14_130_1,end14_130_2,end14_130_3,end14_130_4,row14_130]
def row14_131 : Row := (4,[3, 3, 2, 1, 1, 1, 1, 1, 1],[([4, 2, 2, 1, 1, 1, 1, 1, 1],2),([5, 5, 2, 1, 1],1),([4, 2, 2, 1, 1, 1, 1, 1, 1],4),([3, 3, 2, 2, 1, 1, 1, 1],1),([10, 1, 1, 1, 1],0)])
theorem end14_131_0 : signedWire false 14 (by simp [good]) 4 ([3, 3, 2, 1, 1, 1, 1, 1, 1],0)=([4, 2, 2, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_131_1 : signedWire false 14 (by simp [good]) 4 ([3, 3, 2, 1, 1, 1, 1, 1, 1],1)=([5, 5, 2, 1, 1],1) := by decide +kernel
theorem end14_131_2 : signedWire false 14 (by simp [good]) 4 ([3, 3, 2, 1, 1, 1, 1, 1, 1],2)=([4, 2, 2, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_131_3 : signedWire false 14 (by simp [good]) 4 ([3, 3, 2, 1, 1, 1, 1, 1, 1],3)=([3, 3, 2, 2, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_131_4 : signedWire false 14 (by simp [good]) 4 ([3, 3, 2, 1, 1, 1, 1, 1, 1],4)=([10, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_131 : rowTrue false 14 (by simp [good]) row14_131 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([3, 3, 2, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_131_0,end14_131_1,end14_131_2,end14_131_3,end14_131_4,row14_131]
#print axioms true14_131
end Logged
