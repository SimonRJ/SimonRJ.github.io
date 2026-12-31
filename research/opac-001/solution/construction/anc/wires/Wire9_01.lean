import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_3 : Row := (0,[4, 2, 2, 1],[([3, 1, 1, 1, 1, 1, 1],1),([2, 2, 2, 1, 1, 1],3),([2, 2, 2, 1, 1, 1],1),([2, 2, 2, 1, 1, 1],2),([2, 2, 2, 1, 1, 1],4)])
theorem end9_3_0 : signedWire false 9 (by simp [good]) 0 ([4, 2, 2, 1],0)=([3, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end9_3_1 : signedWire false 9 (by simp [good]) 0 ([4, 2, 2, 1],1)=([2, 2, 2, 1, 1, 1],3) := by decide +kernel
theorem end9_3_2 : signedWire false 9 (by simp [good]) 0 ([4, 2, 2, 1],2)=([2, 2, 2, 1, 1, 1],1) := by decide +kernel
theorem end9_3_3 : signedWire false 9 (by simp [good]) 0 ([4, 2, 2, 1],3)=([2, 2, 2, 1, 1, 1],2) := by decide +kernel
theorem end9_3_4 : signedWire false 9 (by simp [good]) 0 ([4, 2, 2, 1],4)=([2, 2, 2, 1, 1, 1],4) := by decide +kernel
theorem true9_3 : rowTrue false 9 (by simp [good]) row9_3 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 0 ([4, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_3_0,end9_3_1,end9_3_2,end9_3_3,end9_3_4,row9_3]
def row9_4 : Row := (0,[3, 3, 3],[([4, 3, 2],3),([8, 1],3),([4, 4, 1],0),([5, 2, 1, 1],4),([4, 3, 2],4)])
theorem end9_4_0 : signedWire false 9 (by simp [good]) 0 ([3, 3, 3],0)=([4, 3, 2],3) := by decide +kernel
theorem end9_4_1 : signedWire false 9 (by simp [good]) 0 ([3, 3, 3],1)=([8, 1],3) := by decide +kernel
theorem end9_4_2 : signedWire false 9 (by simp [good]) 0 ([3, 3, 3],2)=([4, 4, 1],0) := by decide +kernel
theorem end9_4_3 : signedWire false 9 (by simp [good]) 0 ([3, 3, 3],3)=([5, 2, 1, 1],4) := by decide +kernel
theorem end9_4_4 : signedWire false 9 (by simp [good]) 0 ([3, 3, 3],4)=([4, 3, 2],4) := by decide +kernel
theorem true9_4 : rowTrue false 9 (by simp [good]) row9_4 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 0 ([3, 3, 3],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_4_0,end9_4_1,end9_4_2,end9_4_3,end9_4_4,row9_4]
def row9_5 : Row := (0,[2, 2, 1, 1, 1, 1, 1],[([3, 1, 1, 1, 1, 1, 1],2),([4, 4, 1],3),([3, 1, 1, 1, 1, 1, 1],4),([8, 1],1),([3, 1, 1, 1, 1, 1, 1],0)])
theorem end9_5_0 : signedWire false 9 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1],0)=([3, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end9_5_1 : signedWire false 9 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1],1)=([4, 4, 1],3) := by decide +kernel
theorem end9_5_2 : signedWire false 9 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1],2)=([3, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end9_5_3 : signedWire false 9 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1],3)=([8, 1],1) := by decide +kernel
theorem end9_5_4 : signedWire false 9 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1],4)=([3, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true9_5 : rowTrue false 9 (by simp [good]) row9_5 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_5_0,end9_5_1,end9_5_2,end9_5_3,end9_5_4,row9_5]
#print axioms true9_5
end Logged
