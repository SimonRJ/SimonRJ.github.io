import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_126 : Row := (4,[4, 4, 3, 2, 1],[([5, 3, 2, 2, 2],3),([9, 2, 2, 1],3),([4, 2, 2, 1, 1, 1, 1, 1, 1],1),([5, 5, 2, 1, 1],0),([3, 2, 2, 2, 2, 1, 1, 1],2)])
theorem end14_126_0 : signedWire false 14 (by simp [good]) 4 ([4, 4, 3, 2, 1],0)=([5, 3, 2, 2, 2],3) := by decide +kernel
theorem end14_126_1 : signedWire false 14 (by simp [good]) 4 ([4, 4, 3, 2, 1],1)=([9, 2, 2, 1],3) := by decide +kernel
theorem end14_126_2 : signedWire false 14 (by simp [good]) 4 ([4, 4, 3, 2, 1],2)=([4, 2, 2, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_126_3 : signedWire false 14 (by simp [good]) 4 ([4, 4, 3, 2, 1],3)=([5, 5, 2, 1, 1],0) := by decide +kernel
theorem end14_126_4 : signedWire false 14 (by simp [good]) 4 ([4, 4, 3, 2, 1],4)=([3, 2, 2, 2, 2, 1, 1, 1],2) := by decide +kernel
theorem true14_126 : rowTrue false 14 (by simp [good]) row14_126 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([4, 4, 3, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_126_0,end14_126_1,end14_126_2,end14_126_3,end14_126_4,row14_126]
def row14_127 : Row := (4,[4, 4, 2, 2, 2],[([5, 4, 2, 2, 1],3),([8, 4, 2],3),([6, 4, 1, 1, 1, 1],4),([5, 4, 3, 1, 1],1),([6, 3, 2, 1, 1, 1],0)])
theorem end14_127_0 : signedWire false 14 (by simp [good]) 4 ([4, 4, 2, 2, 2],0)=([5, 4, 2, 2, 1],3) := by decide +kernel
theorem end14_127_1 : signedWire false 14 (by simp [good]) 4 ([4, 4, 2, 2, 2],1)=([8, 4, 2],3) := by decide +kernel
theorem end14_127_2 : signedWire false 14 (by simp [good]) 4 ([4, 4, 2, 2, 2],2)=([6, 4, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_127_3 : signedWire false 14 (by simp [good]) 4 ([4, 4, 2, 2, 2],3)=([5, 4, 3, 1, 1],1) := by decide +kernel
theorem end14_127_4 : signedWire false 14 (by simp [good]) 4 ([4, 4, 2, 2, 2],4)=([6, 3, 2, 1, 1, 1],0) := by decide +kernel
theorem true14_127 : rowTrue false 14 (by simp [good]) row14_127 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([4, 4, 2, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_127_0,end14_127_1,end14_127_2,end14_127_3,end14_127_4,row14_127]
def row14_128 : Row := (4,[4, 3, 3, 3, 1],[([4, 4, 3, 3],0),([10, 1, 1, 1, 1],3),([8, 3, 3],1),([5, 4, 2, 2, 1],1),([5, 3, 2, 2, 2],0)])
theorem end14_128_0 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 3, 1],0)=([4, 4, 3, 3],0) := by decide +kernel
theorem end14_128_1 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 3, 1],1)=([10, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_128_2 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 3, 1],2)=([8, 3, 3],1) := by decide +kernel
theorem end14_128_3 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 3, 1],3)=([5, 4, 2, 2, 1],1) := by decide +kernel
theorem end14_128_4 : signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 3, 1],4)=([5, 3, 2, 2, 2],0) := by decide +kernel
theorem true14_128 : rowTrue false 14 (by simp [good]) row14_128 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([4, 3, 3, 3, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_128_0,end14_128_1,end14_128_2,end14_128_3,end14_128_4,row14_128]
#print axioms true14_128
end Logged
