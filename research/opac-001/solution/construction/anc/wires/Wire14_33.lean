import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_99 : Row := (3,[4, 4, 2, 2, 1, 1],[([4, 4, 4, 1, 1],2),([8, 2, 2, 2],3),([4, 4, 4, 1, 1],4),([5, 4, 2, 1, 1, 1],1),([3, 3, 2, 1, 1, 1, 1, 1, 1],1)])
theorem end14_99_0 : signedWire false 14 (by simp [good]) 3 ([4, 4, 2, 2, 1, 1],0)=([4, 4, 4, 1, 1],2) := by decide +kernel
theorem end14_99_1 : signedWire false 14 (by simp [good]) 3 ([4, 4, 2, 2, 1, 1],1)=([8, 2, 2, 2],3) := by decide +kernel
theorem end14_99_2 : signedWire false 14 (by simp [good]) 3 ([4, 4, 2, 2, 1, 1],2)=([4, 4, 4, 1, 1],4) := by decide +kernel
theorem end14_99_3 : signedWire false 14 (by simp [good]) 3 ([4, 4, 2, 2, 1, 1],3)=([5, 4, 2, 1, 1, 1],1) := by decide +kernel
theorem end14_99_4 : signedWire false 14 (by simp [good]) 3 ([4, 4, 2, 2, 1, 1],4)=([3, 3, 2, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_99 : rowTrue false 14 (by simp [good]) row14_99 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([4, 4, 2, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_99_0,end14_99_1,end14_99_2,end14_99_3,end14_99_4,row14_99]
def row14_100 : Row := (3,[4, 3, 3, 2, 1, 1],[([4, 4, 2, 2, 2],3),([8, 3, 2, 1],3),([4, 3, 3, 2, 2],0),([4, 4, 2, 2, 2],4),([9, 2, 1, 1, 1],1)])
theorem end14_100_0 : signedWire false 14 (by simp [good]) 3 ([4, 3, 3, 2, 1, 1],0)=([4, 4, 2, 2, 2],3) := by decide +kernel
theorem end14_100_1 : signedWire false 14 (by simp [good]) 3 ([4, 3, 3, 2, 1, 1],1)=([8, 3, 2, 1],3) := by decide +kernel
theorem end14_100_2 : signedWire false 14 (by simp [good]) 3 ([4, 3, 3, 2, 1, 1],2)=([4, 3, 3, 2, 2],0) := by decide +kernel
theorem end14_100_3 : signedWire false 14 (by simp [good]) 3 ([4, 3, 3, 2, 1, 1],3)=([4, 4, 2, 2, 2],4) := by decide +kernel
theorem end14_100_4 : signedWire false 14 (by simp [good]) 3 ([4, 3, 3, 2, 1, 1],4)=([9, 2, 1, 1, 1],1) := by decide +kernel
theorem true14_100 : rowTrue false 14 (by simp [good]) row14_100 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([4, 3, 3, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_100_0,end14_100_1,end14_100_2,end14_100_3,end14_100_4,row14_100]
def row14_101 : Row := (3,[4, 3, 2, 2, 2, 1],[([7, 5, 2],0),([8, 4, 1, 1],3),([4, 4, 2, 2, 2],1),([5, 3, 3, 1, 1, 1],4),([4, 4, 2, 2, 2],2)])
theorem end14_101_0 : signedWire false 14 (by simp [good]) 3 ([4, 3, 2, 2, 2, 1],0)=([7, 5, 2],0) := by decide +kernel
theorem end14_101_1 : signedWire false 14 (by simp [good]) 3 ([4, 3, 2, 2, 2, 1],1)=([8, 4, 1, 1],3) := by decide +kernel
theorem end14_101_2 : signedWire false 14 (by simp [good]) 3 ([4, 3, 2, 2, 2, 1],2)=([4, 4, 2, 2, 2],1) := by decide +kernel
theorem end14_101_3 : signedWire false 14 (by simp [good]) 3 ([4, 3, 2, 2, 2, 1],3)=([5, 3, 3, 1, 1, 1],4) := by decide +kernel
theorem end14_101_4 : signedWire false 14 (by simp [good]) 3 ([4, 3, 2, 2, 2, 1],4)=([4, 4, 2, 2, 2],2) := by decide +kernel
theorem true14_101 : rowTrue false 14 (by simp [good]) row14_101 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([4, 3, 2, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_101_0,end14_101_1,end14_101_2,end14_101_3,end14_101_4,row14_101]
#print axioms true14_101
end Logged
