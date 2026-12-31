import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_24 : Row := (4,[7, 1, 1],[([7, 2],2),([5, 1, 1, 1, 1],3),([7, 2],0),([4, 3, 1, 1],4),([3, 3, 3],4)])
theorem end9_24_0 : signedWire false 9 (by simp [good]) 4 ([7, 1, 1],0)=([7, 2],2) := by decide +kernel
theorem end9_24_1 : signedWire false 9 (by simp [good]) 4 ([7, 1, 1],1)=([5, 1, 1, 1, 1],3) := by decide +kernel
theorem end9_24_2 : signedWire false 9 (by simp [good]) 4 ([7, 1, 1],2)=([7, 2],0) := by decide +kernel
theorem end9_24_3 : signedWire false 9 (by simp [good]) 4 ([7, 1, 1],3)=([4, 3, 1, 1],4) := by decide +kernel
theorem end9_24_4 : signedWire false 9 (by simp [good]) 4 ([7, 1, 1],4)=([3, 3, 3],4) := by decide +kernel
theorem true9_24 : rowTrue false 9 (by simp [good]) row9_24 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 4 ([7, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_24_0,end9_24_1,end9_24_2,end9_24_3,end9_24_4,row9_24]
def row9_25 : Row := (4,[6, 3],[([5, 1, 1, 1, 1],2),([4, 3, 1, 1],3),([5, 1, 1, 1, 1],4),([2, 2, 1, 1, 1, 1, 1],1),([5, 1, 1, 1, 1],1)])
theorem end9_25_0 : signedWire false 9 (by simp [good]) 4 ([6, 3],0)=([5, 1, 1, 1, 1],2) := by decide +kernel
theorem end9_25_1 : signedWire false 9 (by simp [good]) 4 ([6, 3],1)=([4, 3, 1, 1],3) := by decide +kernel
theorem end9_25_2 : signedWire false 9 (by simp [good]) 4 ([6, 3],2)=([5, 1, 1, 1, 1],4) := by decide +kernel
theorem end9_25_3 : signedWire false 9 (by simp [good]) 4 ([6, 3],3)=([2, 2, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end9_25_4 : signedWire false 9 (by simp [good]) 4 ([6, 3],4)=([5, 1, 1, 1, 1],1) := by decide +kernel
theorem true9_25 : rowTrue false 9 (by simp [good]) row9_25 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 4 ([6, 3],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_25_0,end9_25_1,end9_25_2,end9_25_3,end9_25_4,row9_25]
def row9_26 : Row := (4,[4, 2, 1, 1, 1],[([4, 3, 1, 1],2),([2, 2, 1, 1, 1, 1, 1],3),([7, 2],1),([7, 2],4),([4, 3, 1, 1],1)])
theorem end9_26_0 : signedWire false 9 (by simp [good]) 4 ([4, 2, 1, 1, 1],0)=([4, 3, 1, 1],2) := by decide +kernel
theorem end9_26_1 : signedWire false 9 (by simp [good]) 4 ([4, 2, 1, 1, 1],1)=([2, 2, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end9_26_2 : signedWire false 9 (by simp [good]) 4 ([4, 2, 1, 1, 1],2)=([7, 2],1) := by decide +kernel
theorem end9_26_3 : signedWire false 9 (by simp [good]) 4 ([4, 2, 1, 1, 1],3)=([7, 2],4) := by decide +kernel
theorem end9_26_4 : signedWire false 9 (by simp [good]) 4 ([4, 2, 1, 1, 1],4)=([4, 3, 1, 1],1) := by decide +kernel
theorem true9_26 : rowTrue false 9 (by simp [good]) row9_26 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 4 ([4, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_26_0,end9_26_1,end9_26_2,end9_26_3,end9_26_4,row9_26]
#print axioms true9_26
end Logged
