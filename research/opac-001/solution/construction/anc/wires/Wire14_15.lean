import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_45 : Row := (1,[5, 2, 1, 1, 1, 1, 1, 1, 1],[([8, 2, 1, 1, 1, 1],2),([7, 2, 2, 2, 1],3),([7, 2, 2, 2, 1],2),([6, 5, 2, 1],1),([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],0)])
theorem end14_45_0 : signedWire false 14 (by simp [good]) 1 ([5, 2, 1, 1, 1, 1, 1, 1, 1],0)=([8, 2, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_45_1 : signedWire false 14 (by simp [good]) 1 ([5, 2, 1, 1, 1, 1, 1, 1, 1],1)=([7, 2, 2, 2, 1],3) := by decide +kernel
theorem end14_45_2 : signedWire false 14 (by simp [good]) 1 ([5, 2, 1, 1, 1, 1, 1, 1, 1],2)=([7, 2, 2, 2, 1],2) := by decide +kernel
theorem end14_45_3 : signedWire false 14 (by simp [good]) 1 ([5, 2, 1, 1, 1, 1, 1, 1, 1],3)=([6, 5, 2, 1],1) := by decide +kernel
theorem end14_45_4 : signedWire false 14 (by simp [good]) 1 ([5, 2, 1, 1, 1, 1, 1, 1, 1],4)=([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_45 : rowTrue false 14 (by simp [good]) row14_45 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([5, 2, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_45_0,end14_45_1,end14_45_2,end14_45_3,end14_45_4,row14_45]
def row14_46 : Row := (1,[4, 4, 1, 1, 1, 1, 1, 1],[([6, 1, 1, 1, 1, 1, 1, 1, 1],0),([6, 6, 1, 1],3),([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0),([4, 3, 3, 1, 1, 1, 1],1),([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],0)])
theorem end14_46_0 : signedWire false 14 (by simp [good]) 1 ([4, 4, 1, 1, 1, 1, 1, 1],0)=([6, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_46_1 : signedWire false 14 (by simp [good]) 1 ([4, 4, 1, 1, 1, 1, 1, 1],1)=([6, 6, 1, 1],3) := by decide +kernel
theorem end14_46_2 : signedWire false 14 (by simp [good]) 1 ([4, 4, 1, 1, 1, 1, 1, 1],2)=([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_46_3 : signedWire false 14 (by simp [good]) 1 ([4, 4, 1, 1, 1, 1, 1, 1],3)=([4, 3, 3, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_46_4 : signedWire false 14 (by simp [good]) 1 ([4, 4, 1, 1, 1, 1, 1, 1],4)=([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_46 : rowTrue false 14 (by simp [good]) row14_46 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([4, 4, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_46_0,end14_46_1,end14_46_2,end14_46_3,end14_46_4,row14_46]
def row14_47 : Row := (1,[4, 3, 2, 1, 1, 1, 1, 1],[([5, 2, 2, 1, 1, 1, 1, 1],2),([5, 5, 4],3),([5, 2, 2, 1, 1, 1, 1, 1],4),([3, 3, 3, 2, 2, 1],1),([5, 3, 1, 1, 1, 1, 1, 1],4)])
theorem end14_47_0 : signedWire false 14 (by simp [good]) 1 ([4, 3, 2, 1, 1, 1, 1, 1],0)=([5, 2, 2, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_47_1 : signedWire false 14 (by simp [good]) 1 ([4, 3, 2, 1, 1, 1, 1, 1],1)=([5, 5, 4],3) := by decide +kernel
theorem end14_47_2 : signedWire false 14 (by simp [good]) 1 ([4, 3, 2, 1, 1, 1, 1, 1],2)=([5, 2, 2, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_47_3 : signedWire false 14 (by simp [good]) 1 ([4, 3, 2, 1, 1, 1, 1, 1],3)=([3, 3, 3, 2, 2, 1],1) := by decide +kernel
theorem end14_47_4 : signedWire false 14 (by simp [good]) 1 ([4, 3, 2, 1, 1, 1, 1, 1],4)=([5, 3, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_47 : rowTrue false 14 (by simp [good]) row14_47 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([4, 3, 2, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_47_0,end14_47_1,end14_47_2,end14_47_3,end14_47_4,row14_47]
#print axioms true14_47
end Logged
