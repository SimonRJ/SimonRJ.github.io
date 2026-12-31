import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_9 : Row := (1,[4, 3, 2],[([5, 2, 2],3),([5, 2, 2],2),([2, 2, 2, 2, 1],0),([5, 2, 2],4),([5, 3, 1],4)])
theorem end9_9_0 : signedWire false 9 (by simp [good]) 1 ([4, 3, 2],0)=([5, 2, 2],3) := by decide +kernel
theorem end9_9_1 : signedWire false 9 (by simp [good]) 1 ([4, 3, 2],1)=([5, 2, 2],2) := by decide +kernel
theorem end9_9_2 : signedWire false 9 (by simp [good]) 1 ([4, 3, 2],2)=([2, 2, 2, 2, 1],0) := by decide +kernel
theorem end9_9_3 : signedWire false 9 (by simp [good]) 1 ([4, 3, 2],3)=([5, 2, 2],4) := by decide +kernel
theorem end9_9_4 : signedWire false 9 (by simp [good]) 1 ([4, 3, 2],4)=([5, 3, 1],4) := by decide +kernel
theorem true9_9 : rowTrue false 9 (by simp [good]) row9_9 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 1 ([4, 3, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_9_0,end9_9_1,end9_9_2,end9_9_3,end9_9_4,row9_9]
def row9_10 : Row := (1,[3, 1, 1, 1, 1, 1, 1],[([6, 1, 1, 1],2),([1, 1, 1, 1, 1, 1, 1, 1, 1],3),([1, 1, 1, 1, 1, 1, 1, 1, 1],0),([6, 1, 1, 1],4),([1, 1, 1, 1, 1, 1, 1, 1, 1],4)])
theorem end9_10_0 : signedWire false 9 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1],0)=([6, 1, 1, 1],2) := by decide +kernel
theorem end9_10_1 : signedWire false 9 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1],1)=([1, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end9_10_2 : signedWire false 9 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1],2)=([1, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end9_10_3 : signedWire false 9 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1],3)=([6, 1, 1, 1],4) := by decide +kernel
theorem end9_10_4 : signedWire false 9 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1],4)=([1, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true9_10 : rowTrue false 9 (by simp [good]) row9_10 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 1 ([3, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_10_0,end9_10_1,end9_10_2,end9_10_3,end9_10_4,row9_10]
def row9_11 : Row := (1,[2, 2, 2, 1, 1, 1],[([2, 2, 2, 2, 1],2),([6, 1, 1, 1],3),([2, 2, 2, 2, 1],4),([5, 3, 1],1),([5, 3, 1],0)])
theorem end9_11_0 : signedWire false 9 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1],0)=([2, 2, 2, 2, 1],2) := by decide +kernel
theorem end9_11_1 : signedWire false 9 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1],1)=([6, 1, 1, 1],3) := by decide +kernel
theorem end9_11_2 : signedWire false 9 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1],2)=([2, 2, 2, 2, 1],4) := by decide +kernel
theorem end9_11_3 : signedWire false 9 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1],3)=([5, 3, 1],1) := by decide +kernel
theorem end9_11_4 : signedWire false 9 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1],4)=([5, 3, 1],0) := by decide +kernel
theorem true9_11 : rowTrue false 9 (by simp [good]) row9_11 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 1 ([2, 2, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_11_0,end9_11_1,end9_11_2,end9_11_3,end9_11_4,row9_11]
#print axioms true9_11
end Logged
