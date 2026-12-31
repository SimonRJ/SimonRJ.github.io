import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_72 : Row := (2,[4, 3, 3, 1, 1, 1, 1],[([2, 2, 2, 2, 2, 1, 1, 1, 1],2),([7, 5, 1, 1],0),([2, 2, 2, 2, 2, 1, 1, 1, 1],4),([4, 3, 2, 2, 2, 1],1),([7, 4, 2, 1],4)])
theorem end14_72_0 : signedWire false 14 (by simp [good]) 2 ([4, 3, 3, 1, 1, 1, 1],0)=([2, 2, 2, 2, 2, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_72_1 : signedWire false 14 (by simp [good]) 2 ([4, 3, 3, 1, 1, 1, 1],1)=([7, 5, 1, 1],0) := by decide +kernel
theorem end14_72_2 : signedWire false 14 (by simp [good]) 2 ([4, 3, 3, 1, 1, 1, 1],2)=([2, 2, 2, 2, 2, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_72_3 : signedWire false 14 (by simp [good]) 2 ([4, 3, 3, 1, 1, 1, 1],3)=([4, 3, 2, 2, 2, 1],1) := by decide +kernel
theorem end14_72_4 : signedWire false 14 (by simp [good]) 2 ([4, 3, 3, 1, 1, 1, 1],4)=([7, 4, 2, 1],4) := by decide +kernel
theorem true14_72 : rowTrue false 14 (by simp [good]) row14_72 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([4, 3, 3, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_72_0,end14_72_1,end14_72_2,end14_72_3,end14_72_4,row14_72]
def row14_73 : Row := (2,[4, 3, 2, 2, 1, 1, 1],[([4, 3, 2, 2, 2, 1],2),([5, 3, 2, 1, 1, 1, 1],1),([4, 3, 2, 2, 2, 1],4),([4, 3, 3, 2, 1, 1],1),([14],1)])
theorem end14_73_0 : signedWire false 14 (by simp [good]) 2 ([4, 3, 2, 2, 1, 1, 1],0)=([4, 3, 2, 2, 2, 1],2) := by decide +kernel
theorem end14_73_1 : signedWire false 14 (by simp [good]) 2 ([4, 3, 2, 2, 1, 1, 1],1)=([5, 3, 2, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_73_2 : signedWire false 14 (by simp [good]) 2 ([4, 3, 2, 2, 1, 1, 1],2)=([4, 3, 2, 2, 2, 1],4) := by decide +kernel
theorem end14_73_3 : signedWire false 14 (by simp [good]) 2 ([4, 3, 2, 2, 1, 1, 1],3)=([4, 3, 3, 2, 1, 1],1) := by decide +kernel
theorem end14_73_4 : signedWire false 14 (by simp [good]) 2 ([4, 3, 2, 2, 1, 1, 1],4)=([14],1) := by decide +kernel
theorem true14_73 : rowTrue false 14 (by simp [good]) row14_73 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([4, 3, 2, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_73_0,end14_73_1,end14_73_2,end14_73_3,end14_73_4,row14_73]
def row14_74 : Row := (2,[4, 2, 2, 2, 2, 1, 1],[([4, 2, 2, 2, 2, 2],2),([8, 2, 2, 1, 1],3),([4, 2, 2, 2, 2, 2],4),([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],3),([7, 4, 2, 1],2)])
theorem end14_74_0 : signedWire false 14 (by simp [good]) 2 ([4, 2, 2, 2, 2, 1, 1],0)=([4, 2, 2, 2, 2, 2],2) := by decide +kernel
theorem end14_74_1 : signedWire false 14 (by simp [good]) 2 ([4, 2, 2, 2, 2, 1, 1],1)=([8, 2, 2, 1, 1],3) := by decide +kernel
theorem end14_74_2 : signedWire false 14 (by simp [good]) 2 ([4, 2, 2, 2, 2, 1, 1],2)=([4, 2, 2, 2, 2, 2],4) := by decide +kernel
theorem end14_74_3 : signedWire false 14 (by simp [good]) 2 ([4, 2, 2, 2, 2, 1, 1],3)=([3, 2, 2, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_74_4 : signedWire false 14 (by simp [good]) 2 ([4, 2, 2, 2, 2, 1, 1],4)=([7, 4, 2, 1],2) := by decide +kernel
theorem true14_74 : rowTrue false 14 (by simp [good]) row14_74 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([4, 2, 2, 2, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_74_0,end14_74_1,end14_74_2,end14_74_3,end14_74_4,row14_74]
#print axioms true14_74
end Logged
