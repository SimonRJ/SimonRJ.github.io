import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_0 : Row := (0,[7, 2],[([8, 1],2),([5, 2, 1, 1],3),([8, 1],0),([4, 3, 2],2),([5, 2, 1, 1],1)])
theorem end9_0_0 : signedWire false 9 (by simp [good]) 0 ([7, 2],0)=([8, 1],2) := by decide +kernel
theorem end9_0_1 : signedWire false 9 (by simp [good]) 0 ([7, 2],1)=([5, 2, 1, 1],3) := by decide +kernel
theorem end9_0_2 : signedWire false 9 (by simp [good]) 0 ([7, 2],2)=([8, 1],0) := by decide +kernel
theorem end9_0_3 : signedWire false 9 (by simp [good]) 0 ([7, 2],3)=([4, 3, 2],2) := by decide +kernel
theorem end9_0_4 : signedWire false 9 (by simp [good]) 0 ([7, 2],4)=([5, 2, 1, 1],1) := by decide +kernel
theorem true9_0 : rowTrue false 9 (by simp [good]) row9_0 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 0 ([7, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_0_0,end9_0_1,end9_0_2,end9_0_3,end9_0_4,row9_0]
def row9_1 : Row := (0,[5, 1, 1, 1, 1],[([2, 2, 2, 1, 1, 1],0),([3, 1, 1, 1, 1, 1, 1],3),([5, 2, 1, 1],0),([8, 1],4),([5, 2, 1, 1],2)])
theorem end9_1_0 : signedWire false 9 (by simp [good]) 0 ([5, 1, 1, 1, 1],0)=([2, 2, 2, 1, 1, 1],0) := by decide +kernel
theorem end9_1_1 : signedWire false 9 (by simp [good]) 0 ([5, 1, 1, 1, 1],1)=([3, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end9_1_2 : signedWire false 9 (by simp [good]) 0 ([5, 1, 1, 1, 1],2)=([5, 2, 1, 1],0) := by decide +kernel
theorem end9_1_3 : signedWire false 9 (by simp [good]) 0 ([5, 1, 1, 1, 1],3)=([8, 1],4) := by decide +kernel
theorem end9_1_4 : signedWire false 9 (by simp [good]) 0 ([5, 1, 1, 1, 1],4)=([5, 2, 1, 1],2) := by decide +kernel
theorem true9_1 : rowTrue false 9 (by simp [good]) row9_1 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 0 ([5, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_1_0,end9_1_1,end9_1_2,end9_1_3,end9_1_4,row9_1]
def row9_2 : Row := (0,[4, 3, 1, 1],[([4, 3, 2],1),([4, 4, 1],2),([4, 3, 2],0),([4, 4, 1],4),([4, 4, 1],1)])
theorem end9_2_0 : signedWire false 9 (by simp [good]) 0 ([4, 3, 1, 1],0)=([4, 3, 2],1) := by decide +kernel
theorem end9_2_1 : signedWire false 9 (by simp [good]) 0 ([4, 3, 1, 1],1)=([4, 4, 1],2) := by decide +kernel
theorem end9_2_2 : signedWire false 9 (by simp [good]) 0 ([4, 3, 1, 1],2)=([4, 3, 2],0) := by decide +kernel
theorem end9_2_3 : signedWire false 9 (by simp [good]) 0 ([4, 3, 1, 1],3)=([4, 4, 1],4) := by decide +kernel
theorem end9_2_4 : signedWire false 9 (by simp [good]) 0 ([4, 3, 1, 1],4)=([4, 4, 1],1) := by decide +kernel
theorem true9_2 : rowTrue false 9 (by simp [good]) row9_2 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 0 ([4, 3, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_2_0,end9_2_1,end9_2_2,end9_2_3,end9_2_4,row9_2]
#print axioms true9_2
end Logged
