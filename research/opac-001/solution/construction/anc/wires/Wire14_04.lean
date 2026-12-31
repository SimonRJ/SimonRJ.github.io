import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_12 : Row := (0,[5, 5, 2, 1, 1],[([4, 2, 2, 2, 1, 1, 1, 1],2),([5, 3, 3, 3],2),([4, 2, 2, 2, 1, 1, 1, 1],4),([5, 3, 3, 3],4),([9, 4, 1],1)])
theorem end14_12_0 : signedWire false 14 (by simp [good]) 0 ([5, 5, 2, 1, 1],0)=([4, 2, 2, 2, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_12_1 : signedWire false 14 (by simp [good]) 0 ([5, 5, 2, 1, 1],1)=([5, 3, 3, 3],2) := by decide +kernel
theorem end14_12_2 : signedWire false 14 (by simp [good]) 0 ([5, 5, 2, 1, 1],2)=([4, 2, 2, 2, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_12_3 : signedWire false 14 (by simp [good]) 0 ([5, 5, 2, 1, 1],3)=([5, 3, 3, 3],4) := by decide +kernel
theorem end14_12_4 : signedWire false 14 (by simp [good]) 0 ([5, 5, 2, 1, 1],4)=([9, 4, 1],1) := by decide +kernel
theorem true14_12 : rowTrue false 14 (by simp [good]) row14_12 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([5, 5, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_12_0,end14_12_1,end14_12_2,end14_12_3,end14_12_4,row14_12]
def row14_13 : Row := (0,[5, 4, 3, 1, 1],[([3, 3, 3, 2, 1, 1, 1],2),([9, 4, 1],3),([3, 3, 3, 2, 1, 1, 1],4),([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4),([5, 5, 2, 2],4)])
theorem end14_13_0 : signedWire false 14 (by simp [good]) 0 ([5, 4, 3, 1, 1],0)=([3, 3, 3, 2, 1, 1, 1],2) := by decide +kernel
theorem end14_13_1 : signedWire false 14 (by simp [good]) 0 ([5, 4, 3, 1, 1],1)=([9, 4, 1],3) := by decide +kernel
theorem end14_13_2 : signedWire false 14 (by simp [good]) 0 ([5, 4, 3, 1, 1],2)=([3, 3, 3, 2, 1, 1, 1],4) := by decide +kernel
theorem end14_13_3 : signedWire false 14 (by simp [good]) 0 ([5, 4, 3, 1, 1],3)=([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem end14_13_4 : signedWire false 14 (by simp [good]) 0 ([5, 4, 3, 1, 1],4)=([5, 5, 2, 2],4) := by decide +kernel
theorem true14_13 : rowTrue false 14 (by simp [good]) row14_13 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([5, 4, 3, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_13_0,end14_13_1,end14_13_2,end14_13_3,end14_13_4,row14_13]
def row14_14 : Row := (0,[5, 4, 2, 2, 1],[([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],3),([9, 3, 2],3),([7, 2, 2, 1, 1, 1],4),([6, 4, 2, 1, 1],1),([10, 2, 1, 1],1)])
theorem end14_14_0 : signedWire false 14 (by simp [good]) 0 ([5, 4, 2, 2, 1],0)=([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_14_1 : signedWire false 14 (by simp [good]) 0 ([5, 4, 2, 2, 1],1)=([9, 3, 2],3) := by decide +kernel
theorem end14_14_2 : signedWire false 14 (by simp [good]) 0 ([5, 4, 2, 2, 1],2)=([7, 2, 2, 1, 1, 1],4) := by decide +kernel
theorem end14_14_3 : signedWire false 14 (by simp [good]) 0 ([5, 4, 2, 2, 1],3)=([6, 4, 2, 1, 1],1) := by decide +kernel
theorem end14_14_4 : signedWire false 14 (by simp [good]) 0 ([5, 4, 2, 2, 1],4)=([10, 2, 1, 1],1) := by decide +kernel
theorem true14_14 : rowTrue false 14 (by simp [good]) row14_14 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([5, 4, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_14_0,end14_14_1,end14_14_2,end14_14_3,end14_14_4,row14_14]
#print axioms true14_14
end Logged
