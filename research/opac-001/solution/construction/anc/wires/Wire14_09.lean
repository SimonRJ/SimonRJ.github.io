import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_27 : Row := (1,[13, 1],[([11, 1, 1, 1],0),([9, 5],3),([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2),([5, 2, 2, 1, 1, 1, 1, 1],0),([5, 5, 4],1)])
theorem end14_27_0 : signedWire false 14 (by simp [good]) 1 ([13, 1],0)=([11, 1, 1, 1],0) := by decide +kernel
theorem end14_27_1 : signedWire false 14 (by simp [good]) 1 ([13, 1],1)=([9, 5],3) := by decide +kernel
theorem end14_27_2 : signedWire false 14 (by simp [good]) 1 ([13, 1],2)=([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_27_3 : signedWire false 14 (by simp [good]) 1 ([13, 1],3)=([5, 2, 2, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_27_4 : signedWire false 14 (by simp [good]) 1 ([13, 1],4)=([5, 5, 4],1) := by decide +kernel
theorem true14_27 : rowTrue false 14 (by simp [good]) row14_27 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([13, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_27_0,end14_27_1,end14_27_2,end14_27_3,end14_27_4,row14_27]
def row14_28 : Row := (1,[10, 2, 1, 1],[([10, 3, 1],2),([3, 3, 2, 2, 2, 2],1),([5, 3, 1, 1, 1, 1, 1, 1],2),([7, 2, 2, 2, 1],1),([6, 5, 2, 1],4)])
theorem end14_28_0 : signedWire false 14 (by simp [good]) 1 ([10, 2, 1, 1],0)=([10, 3, 1],2) := by decide +kernel
theorem end14_28_1 : signedWire false 14 (by simp [good]) 1 ([10, 2, 1, 1],1)=([3, 3, 2, 2, 2, 2],1) := by decide +kernel
theorem end14_28_2 : signedWire false 14 (by simp [good]) 1 ([10, 2, 1, 1],2)=([5, 3, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_28_3 : signedWire false 14 (by simp [good]) 1 ([10, 2, 1, 1],3)=([7, 2, 2, 2, 1],1) := by decide +kernel
theorem end14_28_4 : signedWire false 14 (by simp [good]) 1 ([10, 2, 1, 1],4)=([6, 5, 2, 1],4) := by decide +kernel
theorem true14_28 : rowTrue false 14 (by simp [good]) row14_28 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([10, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_28_0,end14_28_1,end14_28_2,end14_28_3,end14_28_4,row14_28]
def row14_29 : Row := (1,[9, 4, 1],[([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],2),([4, 2, 2, 2, 2, 1, 1],0),([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],4),([6, 4, 3, 1],1),([6, 4, 2, 2],2)])
theorem end14_29_0 : signedWire false 14 (by simp [good]) 1 ([9, 4, 1],0)=([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_29_1 : signedWire false 14 (by simp [good]) 1 ([9, 4, 1],1)=([4, 2, 2, 2, 2, 1, 1],0) := by decide +kernel
theorem end14_29_2 : signedWire false 14 (by simp [good]) 1 ([9, 4, 1],2)=([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_29_3 : signedWire false 14 (by simp [good]) 1 ([9, 4, 1],3)=([6, 4, 3, 1],1) := by decide +kernel
theorem end14_29_4 : signedWire false 14 (by simp [good]) 1 ([9, 4, 1],4)=([6, 4, 2, 2],2) := by decide +kernel
theorem true14_29 : rowTrue false 14 (by simp [good]) row14_29 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([9, 4, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_29_0,end14_29_1,end14_29_2,end14_29_3,end14_29_4,row14_29]
#print axioms true14_29
end Logged
