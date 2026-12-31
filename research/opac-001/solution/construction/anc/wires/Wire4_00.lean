import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row4_0 : Row := (0,[2, 2],[([3, 1],3),([3, 1],2),([3, 1],0),([3, 1],4),([3, 1],1)])
theorem end4_0_0 : signedWire false 4 (by simp [good]) 0 ([2, 2],0)=([3, 1],3) := by decide +kernel
theorem end4_0_1 : signedWire false 4 (by simp [good]) 0 ([2, 2],1)=([3, 1],2) := by decide +kernel
theorem end4_0_2 : signedWire false 4 (by simp [good]) 0 ([2, 2],2)=([3, 1],0) := by decide +kernel
theorem end4_0_3 : signedWire false 4 (by simp [good]) 0 ([2, 2],3)=([3, 1],4) := by decide +kernel
theorem end4_0_4 : signedWire false 4 (by simp [good]) 0 ([2, 2],4)=([3, 1],1) := by decide +kernel
theorem true4_0 : rowTrue false 4 (by simp [good]) row4_0 := by
  change (List.range 5).map (fun i => signedWire false 4 (by simp [good]) 0 ([2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end4_0_0,end4_0_1,end4_0_2,end4_0_3,end4_0_4,row4_0]
def row4_1 : Row := (1,[3, 1],[([1, 1, 1, 1],0),([1, 1, 1, 1],3),([1, 1, 1, 1],2),([1, 1, 1, 1],1),([1, 1, 1, 1],4)])
theorem end4_1_0 : signedWire false 4 (by simp [good]) 1 ([3, 1],0)=([1, 1, 1, 1],0) := by decide +kernel
theorem end4_1_1 : signedWire false 4 (by simp [good]) 1 ([3, 1],1)=([1, 1, 1, 1],3) := by decide +kernel
theorem end4_1_2 : signedWire false 4 (by simp [good]) 1 ([3, 1],2)=([1, 1, 1, 1],2) := by decide +kernel
theorem end4_1_3 : signedWire false 4 (by simp [good]) 1 ([3, 1],3)=([1, 1, 1, 1],1) := by decide +kernel
theorem end4_1_4 : signedWire false 4 (by simp [good]) 1 ([3, 1],4)=([1, 1, 1, 1],4) := by decide +kernel
theorem true4_1 : rowTrue false 4 (by simp [good]) row4_1 := by
  change (List.range 5).map (fun i => signedWire false 4 (by simp [good]) 1 ([3, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end4_1_0,end4_1_1,end4_1_2,end4_1_3,end4_1_4,row4_1]
def row4_2 : Row := (2,[1, 1, 1, 1],[([4],2),([4],0),([4],4),([4],1),([4],3)])
theorem end4_2_0 : signedWire false 4 (by simp [good]) 2 ([1, 1, 1, 1],0)=([4],2) := by decide +kernel
theorem end4_2_1 : signedWire false 4 (by simp [good]) 2 ([1, 1, 1, 1],1)=([4],0) := by decide +kernel
theorem end4_2_2 : signedWire false 4 (by simp [good]) 2 ([1, 1, 1, 1],2)=([4],4) := by decide +kernel
theorem end4_2_3 : signedWire false 4 (by simp [good]) 2 ([1, 1, 1, 1],3)=([4],1) := by decide +kernel
theorem end4_2_4 : signedWire false 4 (by simp [good]) 2 ([1, 1, 1, 1],4)=([4],3) := by decide +kernel
theorem true4_2 : rowTrue false 4 (by simp [good]) row4_2 := by
  change (List.range 5).map (fun i => signedWire false 4 (by simp [good]) 2 ([1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end4_2_0,end4_2_1,end4_2_2,end4_2_3,end4_2_4,row4_2]
def row4_3 : Row := (3,[4],[([2, 1, 1],2),([2, 1, 1],3),([2, 1, 1],4),([2, 1, 1],0),([2, 1, 1],1)])
theorem end4_3_0 : signedWire false 4 (by simp [good]) 3 ([4],0)=([2, 1, 1],2) := by decide +kernel
theorem end4_3_1 : signedWire false 4 (by simp [good]) 3 ([4],1)=([2, 1, 1],3) := by decide +kernel
theorem end4_3_2 : signedWire false 4 (by simp [good]) 3 ([4],2)=([2, 1, 1],4) := by decide +kernel
theorem end4_3_3 : signedWire false 4 (by simp [good]) 3 ([4],3)=([2, 1, 1],0) := by decide +kernel
theorem end4_3_4 : signedWire false 4 (by simp [good]) 3 ([4],4)=([2, 1, 1],1) := by decide +kernel
theorem true4_3 : rowTrue false 4 (by simp [good]) row4_3 := by
  change (List.range 5).map (fun i => signedWire false 4 (by simp [good]) 3 ([4],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end4_3_0,end4_3_1,end4_3_2,end4_3_3,end4_3_4,row4_3]
def row4_4 : Row := (4,[2, 1, 1],[([2, 2],3),([2, 2],2),([2, 2],0),([2, 2],4),([2, 2],1)])
theorem end4_4_0 : signedWire false 4 (by simp [good]) 4 ([2, 1, 1],0)=([2, 2],3) := by decide +kernel
theorem end4_4_1 : signedWire false 4 (by simp [good]) 4 ([2, 1, 1],1)=([2, 2],2) := by decide +kernel
theorem end4_4_2 : signedWire false 4 (by simp [good]) 4 ([2, 1, 1],2)=([2, 2],0) := by decide +kernel
theorem end4_4_3 : signedWire false 4 (by simp [good]) 4 ([2, 1, 1],3)=([2, 2],4) := by decide +kernel
theorem end4_4_4 : signedWire false 4 (by simp [good]) 4 ([2, 1, 1],4)=([2, 2],1) := by decide +kernel
theorem true4_4 : rowTrue false 4 (by simp [good]) row4_4 := by
  change (List.range 5).map (fun i => signedWire false 4 (by simp [good]) 4 ([2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end4_4_0,end4_4_1,end4_4_2,end4_4_3,end4_4_4,row4_4]
#print axioms true4_4
end Logged
