import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_18 : Row := (0,[4, 4, 4, 2],[([3, 2, 2, 2, 2, 2, 1],1),([5, 5, 3, 1],2),([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1),([5, 5, 3, 1],4),([5, 3, 3, 3],1)])
theorem end14_18_0 : signedWire false 14 (by simp [good]) 0 ([4, 4, 4, 2],0)=([3, 2, 2, 2, 2, 2, 1],1) := by decide +kernel
theorem end14_18_1 : signedWire false 14 (by simp [good]) 0 ([4, 4, 4, 2],1)=([5, 5, 3, 1],2) := by decide +kernel
theorem end14_18_2 : signedWire false 14 (by simp [good]) 0 ([4, 4, 4, 2],2)=([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_18_3 : signedWire false 14 (by simp [good]) 0 ([4, 4, 4, 2],3)=([5, 5, 3, 1],4) := by decide +kernel
theorem end14_18_4 : signedWire false 14 (by simp [good]) 0 ([4, 4, 4, 2],4)=([5, 3, 3, 3],1) := by decide +kernel
theorem true14_18 : rowTrue false 14 (by simp [good]) row14_18 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([4, 4, 4, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_18_0,end14_18_1,end14_18_2,end14_18_3,end14_18_4,row14_18]
def row14_19 : Row := (0,[4, 4, 3, 3],[([5, 5, 2, 2],3),([5, 4, 4, 1],2),([3, 3, 3, 2, 1, 1, 1],1),([5, 4, 4, 1],4),([5, 4, 4, 1],1)])
theorem end14_19_0 : signedWire false 14 (by simp [good]) 0 ([4, 4, 3, 3],0)=([5, 5, 2, 2],3) := by decide +kernel
theorem end14_19_1 : signedWire false 14 (by simp [good]) 0 ([4, 4, 3, 3],1)=([5, 4, 4, 1],2) := by decide +kernel
theorem end14_19_2 : signedWire false 14 (by simp [good]) 0 ([4, 4, 3, 3],2)=([3, 3, 3, 2, 1, 1, 1],1) := by decide +kernel
theorem end14_19_3 : signedWire false 14 (by simp [good]) 0 ([4, 4, 3, 3],3)=([5, 4, 4, 1],4) := by decide +kernel
theorem end14_19_4 : signedWire false 14 (by simp [good]) 0 ([4, 4, 3, 3],4)=([5, 4, 4, 1],1) := by decide +kernel
theorem true14_19 : rowTrue false 14 (by simp [good]) row14_19 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([4, 4, 3, 3],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_19_0,end14_19_1,end14_19_2,end14_19_3,end14_19_4,row14_19]
def row14_20 : Row := (0,[4, 3, 1, 1, 1, 1, 1, 1, 1],[([4, 4, 1, 1, 1, 1, 1, 1],2),([4, 2, 2, 2, 1, 1, 1, 1],0),([4, 4, 1, 1, 1, 1, 1, 1],4),([5, 4, 4, 1],0),([4, 4, 1, 1, 1, 1, 1, 1],0)])
theorem end14_20_0 : signedWire false 14 (by simp [good]) 0 ([4, 3, 1, 1, 1, 1, 1, 1, 1],0)=([4, 4, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_20_1 : signedWire false 14 (by simp [good]) 0 ([4, 3, 1, 1, 1, 1, 1, 1, 1],1)=([4, 2, 2, 2, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_20_2 : signedWire false 14 (by simp [good]) 0 ([4, 3, 1, 1, 1, 1, 1, 1, 1],2)=([4, 4, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_20_3 : signedWire false 14 (by simp [good]) 0 ([4, 3, 1, 1, 1, 1, 1, 1, 1],3)=([5, 4, 4, 1],0) := by decide +kernel
theorem end14_20_4 : signedWire false 14 (by simp [good]) 0 ([4, 3, 1, 1, 1, 1, 1, 1, 1],4)=([4, 4, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_20 : rowTrue false 14 (by simp [good]) row14_20 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([4, 3, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_20_0,end14_20_1,end14_20_2,end14_20_3,end14_20_4,row14_20]
#print axioms true14_20
end Logged
