import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row9_21 : Row := (3,[4, 1, 1, 1, 1, 1],[([7, 1, 1],2),([2, 1, 1, 1, 1, 1, 1, 1],3),([7, 1, 1],0),([7, 1, 1],4),([2, 1, 1, 1, 1, 1, 1, 1],0)])
theorem end9_21_0 : signedWire false 9 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1],0)=([7, 1, 1],2) := by decide +kernel
theorem end9_21_1 : signedWire false 9 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1],1)=([2, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end9_21_2 : signedWire false 9 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1],2)=([7, 1, 1],0) := by decide +kernel
theorem end9_21_3 : signedWire false 9 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1],3)=([7, 1, 1],4) := by decide +kernel
theorem end9_21_4 : signedWire false 9 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1],4)=([2, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem true9_21 : rowTrue false 9 (by simp [good]) row9_21 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 3 ([4, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_21_0,end9_21_1,end9_21_2,end9_21_3,end9_21_4,row9_21]
def row9_22 : Row := (3,[3, 3, 1, 1, 1],[([3, 3, 2, 1],3),([7, 1, 1],3),([3, 3, 2, 1],2),([3, 2, 2, 2],0),([3, 3, 2, 1],0)])
theorem end9_22_0 : signedWire false 9 (by simp [good]) 3 ([3, 3, 1, 1, 1],0)=([3, 3, 2, 1],3) := by decide +kernel
theorem end9_22_1 : signedWire false 9 (by simp [good]) 3 ([3, 3, 1, 1, 1],1)=([7, 1, 1],3) := by decide +kernel
theorem end9_22_2 : signedWire false 9 (by simp [good]) 3 ([3, 3, 1, 1, 1],2)=([3, 3, 2, 1],2) := by decide +kernel
theorem end9_22_3 : signedWire false 9 (by simp [good]) 3 ([3, 3, 1, 1, 1],3)=([3, 2, 2, 2],0) := by decide +kernel
theorem end9_22_4 : signedWire false 9 (by simp [good]) 3 ([3, 3, 1, 1, 1],4)=([3, 3, 2, 1],0) := by decide +kernel
theorem true9_22 : rowTrue false 9 (by simp [good]) row9_22 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 3 ([3, 3, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_22_0,end9_22_1,end9_22_2,end9_22_3,end9_22_4,row9_22]
def row9_23 : Row := (3,[3, 2, 2, 1, 1],[([3, 2, 2, 2],3),([3, 2, 2, 2],2),([6, 3],1),([3, 2, 2, 2],4),([7, 1, 1],1)])
theorem end9_23_0 : signedWire false 9 (by simp [good]) 3 ([3, 2, 2, 1, 1],0)=([3, 2, 2, 2],3) := by decide +kernel
theorem end9_23_1 : signedWire false 9 (by simp [good]) 3 ([3, 2, 2, 1, 1],1)=([3, 2, 2, 2],2) := by decide +kernel
theorem end9_23_2 : signedWire false 9 (by simp [good]) 3 ([3, 2, 2, 1, 1],2)=([6, 3],1) := by decide +kernel
theorem end9_23_3 : signedWire false 9 (by simp [good]) 3 ([3, 2, 2, 1, 1],3)=([3, 2, 2, 2],4) := by decide +kernel
theorem end9_23_4 : signedWire false 9 (by simp [good]) 3 ([3, 2, 2, 1, 1],4)=([7, 1, 1],1) := by decide +kernel
theorem true9_23 : rowTrue false 9 (by simp [good]) row9_23 := by
  change (List.range 5).map (fun i => signedWire false 9 (by simp [good]) 3 ([3, 2, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end9_23_0,end9_23_1,end9_23_2,end9_23_3,end9_23_4,row9_23]
#print axioms true9_23
end Logged
