import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_27 : Row := (4,[3, 3, 2, 1],[([3, 3, 3],2),([4, 2, 2, 1],2),([4, 2, 2, 1],1),([4, 2, 2, 1],4),([5, 1, 1, 1, 1],0)])
theorem end9_27_0 : signedWire false 9 (by simp [good]) 4 ([3, 3, 2, 1],0)=([3, 3, 3],2) := by decide +kernel
theorem end9_27_1 : signedWire false 9 (by simp [good]) 4 ([3, 3, 2, 1],1)=([4, 2, 2, 1],2) := by decide +kernel
theorem end9_27_2 : signedWire false 9 (by simp [good]) 4 ([3, 3, 2, 1],2)=([4, 2, 2, 1],1) := by decide +kernel
theorem end9_27_3 : signedWire false 9 (by simp [good]) 4 ([3, 3, 2, 1],3)=([4, 2, 2, 1],4) := by decide +kernel
theorem end9_27_4 : signedWire false 9 (by simp [good]) 4 ([3, 3, 2, 1],4)=([5, 1, 1, 1, 1],0) := by decide +kernel
theorem true9_27 : rowTrue false 9 (by simp [good]) row9_27 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 4 ([3, 3, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_27_0,end9_27_1,end9_27_2,end9_27_3,end9_27_4,row9_27]
def row9_28 : Row := (4,[3, 2, 2, 2],[([3, 3, 3],3),([7, 2],3),([4, 3, 1, 1],0),([3, 3, 3],1),([3, 3, 3],0)])
theorem end9_28_0 : signedWire false 9 (by simp [good]) 4 ([3, 2, 2, 2],0)=([3, 3, 3],3) := by decide +kernel
theorem end9_28_1 : signedWire false 9 (by simp [good]) 4 ([3, 2, 2, 2],1)=([7, 2],3) := by decide +kernel
theorem end9_28_2 : signedWire false 9 (by simp [good]) 4 ([3, 2, 2, 2],2)=([4, 3, 1, 1],0) := by decide +kernel
theorem end9_28_3 : signedWire false 9 (by simp [good]) 4 ([3, 2, 2, 2],3)=([3, 3, 3],1) := by decide +kernel
theorem end9_28_4 : signedWire false 9 (by simp [good]) 4 ([3, 2, 2, 2],4)=([3, 3, 3],0) := by decide +kernel
theorem true9_28 : rowTrue false 9 (by simp [good]) row9_28 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 4 ([3, 2, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_28_0,end9_28_1,end9_28_2,end9_28_3,end9_28_4,row9_28]
def row9_29 : Row := (4,[2, 1, 1, 1, 1, 1, 1, 1],[([2, 2, 1, 1, 1, 1, 1],2),([4, 2, 2, 1],3),([2, 2, 1, 1, 1, 1, 1],4),([4, 2, 2, 1],0),([2, 2, 1, 1, 1, 1, 1],0)])
theorem end9_29_0 : signedWire false 9 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1],0)=([2, 2, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end9_29_1 : signedWire false 9 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1],1)=([4, 2, 2, 1],3) := by decide +kernel
theorem end9_29_2 : signedWire false 9 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1],2)=([2, 2, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end9_29_3 : signedWire false 9 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1],3)=([4, 2, 2, 1],0) := by decide +kernel
theorem end9_29_4 : signedWire false 9 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1],4)=([2, 2, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true9_29 : rowTrue false 9 (by simp [good]) row9_29 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_29_0,end9_29_1,end9_29_2,end9_29_3,end9_29_4,row9_29]
#print axioms true9_29
end Logged
