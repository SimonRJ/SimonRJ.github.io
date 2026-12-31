import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_6 : Row := (0,[8, 3, 3],[([9, 3, 2],2),([6, 3, 3, 1, 1],3),([9, 4, 1],0),([3, 2, 2, 2, 2, 2, 1],0),([6, 3, 3, 1, 1],0)])
theorem end14_6_0 : signedWire false 14 (by simp [good]) 0 ([8, 3, 3],0)=([9, 3, 2],2) := by decide +kernel
theorem end14_6_1 : signedWire false 14 (by simp [good]) 0 ([8, 3, 3],1)=([6, 3, 3, 1, 1],3) := by decide +kernel
theorem end14_6_2 : signedWire false 14 (by simp [good]) 0 ([8, 3, 3],2)=([9, 4, 1],0) := by decide +kernel
theorem end14_6_3 : signedWire false 14 (by simp [good]) 0 ([8, 3, 3],3)=([3, 2, 2, 2, 2, 2, 1],0) := by decide +kernel
theorem end14_6_4 : signedWire false 14 (by simp [good]) 0 ([8, 3, 3],4)=([6, 3, 3, 1, 1],0) := by decide +kernel
theorem true14_6 : rowTrue false 14 (by simp [good]) row14_6 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([8, 3, 3],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_6_0,end14_6_1,end14_6_2,end14_6_3,end14_6_4,row14_6]
def row14_7 : Row := (0,[7, 7],[([8, 6],2),([13, 1],3),([8, 6],4),([6, 3, 2, 2, 1],0),([13, 1],4)])
theorem end14_7_0 : signedWire false 14 (by simp [good]) 0 ([7, 7],0)=([8, 6],2) := by decide +kernel
theorem end14_7_1 : signedWire false 14 (by simp [good]) 0 ([7, 7],1)=([13, 1],3) := by decide +kernel
theorem end14_7_2 : signedWire false 14 (by simp [good]) 0 ([7, 7],2)=([8, 6],4) := by decide +kernel
theorem end14_7_3 : signedWire false 14 (by simp [good]) 0 ([7, 7],3)=([6, 3, 2, 2, 1],0) := by decide +kernel
theorem end14_7_4 : signedWire false 14 (by simp [good]) 0 ([7, 7],4)=([13, 1],4) := by decide +kernel
theorem true14_7 : rowTrue false 14 (by simp [good]) row14_7 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([7, 7],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_7_0,end14_7_1,end14_7_2,end14_7_3,end14_7_4,row14_7]
def row14_8 : Row := (0,[7, 2, 1, 1, 1, 1, 1],[([10, 2, 1, 1],2),([5, 2, 1, 1, 1, 1, 1, 1, 1],3),([4, 3, 2, 1, 1, 1, 1, 1],2),([10, 2, 1, 1],4),([3, 3, 3, 2, 1, 1, 1],0)])
theorem end14_8_0 : signedWire false 14 (by simp [good]) 0 ([7, 2, 1, 1, 1, 1, 1],0)=([10, 2, 1, 1],2) := by decide +kernel
theorem end14_8_1 : signedWire false 14 (by simp [good]) 0 ([7, 2, 1, 1, 1, 1, 1],1)=([5, 2, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_8_2 : signedWire false 14 (by simp [good]) 0 ([7, 2, 1, 1, 1, 1, 1],2)=([4, 3, 2, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_8_3 : signedWire false 14 (by simp [good]) 0 ([7, 2, 1, 1, 1, 1, 1],3)=([10, 2, 1, 1],4) := by decide +kernel
theorem end14_8_4 : signedWire false 14 (by simp [good]) 0 ([7, 2, 1, 1, 1, 1, 1],4)=([3, 3, 3, 2, 1, 1, 1],0) := by decide +kernel
theorem true14_8 : rowTrue false 14 (by simp [good]) row14_8 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([7, 2, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_8_0,end14_8_1,end14_8_2,end14_8_3,end14_8_4,row14_8]
#print axioms true14_8
end Logged
