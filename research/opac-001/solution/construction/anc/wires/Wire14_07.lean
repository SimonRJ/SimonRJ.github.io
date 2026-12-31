import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_21 : Row := (0,[4, 2, 2, 1, 1, 1, 1, 1, 1],[([7, 2, 2, 1, 1, 1],2),([6, 5, 1, 1, 1],1),([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],2),([5, 4, 3, 2],0),([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],4)])
theorem end14_21_0 : signedWire false 14 (by simp [good]) 0 ([4, 2, 2, 1, 1, 1, 1, 1, 1],0)=([7, 2, 2, 1, 1, 1],2) := by decide +kernel
theorem end14_21_1 : signedWire false 14 (by simp [good]) 0 ([4, 2, 2, 1, 1, 1, 1, 1, 1],1)=([6, 5, 1, 1, 1],1) := by decide +kernel
theorem end14_21_2 : signedWire false 14 (by simp [good]) 0 ([4, 2, 2, 1, 1, 1, 1, 1, 1],2)=([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_21_3 : signedWire false 14 (by simp [good]) 0 ([4, 2, 2, 1, 1, 1, 1, 1, 1],3)=([5, 4, 3, 2],0) := by decide +kernel
theorem end14_21_4 : signedWire false 14 (by simp [good]) 0 ([4, 2, 2, 1, 1, 1, 1, 1, 1],4)=([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_21 : rowTrue false 14 (by simp [good]) row14_21 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([4, 2, 2, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_21_0,end14_21_1,end14_21_2,end14_21_3,end14_21_4,row14_21]
def row14_22 : Row := (0,[3, 3, 3, 1, 1, 1, 1, 1],[([13, 1],2),([5, 4, 4, 1],3),([5, 2, 1, 1, 1, 1, 1, 1, 1],4),([7, 2, 2, 1, 1, 1],0),([4, 3, 2, 1, 1, 1, 1, 1],4)])
theorem end14_22_0 : signedWire false 14 (by simp [good]) 0 ([3, 3, 3, 1, 1, 1, 1, 1],0)=([13, 1],2) := by decide +kernel
theorem end14_22_1 : signedWire false 14 (by simp [good]) 0 ([3, 3, 3, 1, 1, 1, 1, 1],1)=([5, 4, 4, 1],3) := by decide +kernel
theorem end14_22_2 : signedWire false 14 (by simp [good]) 0 ([3, 3, 3, 1, 1, 1, 1, 1],2)=([5, 2, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_22_3 : signedWire false 14 (by simp [good]) 0 ([3, 3, 3, 1, 1, 1, 1, 1],3)=([7, 2, 2, 1, 1, 1],0) := by decide +kernel
theorem end14_22_4 : signedWire false 14 (by simp [good]) 0 ([3, 3, 3, 1, 1, 1, 1, 1],4)=([4, 3, 2, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_22 : rowTrue false 14 (by simp [good]) row14_22 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([3, 3, 3, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_22_0,end14_22_1,end14_22_2,end14_22_3,end14_22_4,row14_22]
def row14_23 : Row := (0,[3, 3, 2, 2, 1, 1, 1, 1],[([3, 3, 2, 2, 2, 1, 1],2),([5, 3, 3, 3],3),([3, 3, 2, 2, 2, 1, 1],4),([7, 3, 1, 1, 1, 1],4),([5, 4, 3, 2],2)])
theorem end14_23_0 : signedWire false 14 (by simp [good]) 0 ([3, 3, 2, 2, 1, 1, 1, 1],0)=([3, 3, 2, 2, 2, 1, 1],2) := by decide +kernel
theorem end14_23_1 : signedWire false 14 (by simp [good]) 0 ([3, 3, 2, 2, 1, 1, 1, 1],1)=([5, 3, 3, 3],3) := by decide +kernel
theorem end14_23_2 : signedWire false 14 (by simp [good]) 0 ([3, 3, 2, 2, 1, 1, 1, 1],2)=([3, 3, 2, 2, 2, 1, 1],4) := by decide +kernel
theorem end14_23_3 : signedWire false 14 (by simp [good]) 0 ([3, 3, 2, 2, 1, 1, 1, 1],3)=([7, 3, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_23_4 : signedWire false 14 (by simp [good]) 0 ([3, 3, 2, 2, 1, 1, 1, 1],4)=([5, 4, 3, 2],2) := by decide +kernel
theorem true14_23 : rowTrue false 14 (by simp [good]) row14_23 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([3, 3, 2, 2, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_23_0,end14_23_1,end14_23_2,end14_23_3,end14_23_4,row14_23]
#print axioms true14_23
end Logged
