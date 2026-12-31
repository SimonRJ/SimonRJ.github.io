import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_57 : Row := (2,[9, 5],[([7, 3, 3, 1],2),([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],3),([7, 3, 3, 1],4),([8, 3, 1, 1, 1],4),([6, 2, 1, 1, 1, 1, 1, 1],4)])
theorem end14_57_0 : signedWire false 14 (by simp [good]) 2 ([9, 5],0)=([7, 3, 3, 1],2) := by decide +kernel
theorem end14_57_1 : signedWire false 14 (by simp [good]) 2 ([9, 5],1)=([3, 3, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_57_2 : signedWire false 14 (by simp [good]) 2 ([9, 5],2)=([7, 3, 3, 1],4) := by decide +kernel
theorem end14_57_3 : signedWire false 14 (by simp [good]) 2 ([9, 5],3)=([8, 3, 1, 1, 1],4) := by decide +kernel
theorem end14_57_4 : signedWire false 14 (by simp [good]) 2 ([9, 5],4)=([6, 2, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_57 : rowTrue false 14 (by simp [good]) row14_57 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([9, 5],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_57_0,end14_57_1,end14_57_2,end14_57_3,end14_57_4,row14_57]
def row14_58 : Row := (2,[8, 2, 1, 1, 1, 1],[([6, 5, 3],2),([6, 2, 1, 1, 1, 1, 1, 1],3),([6, 5, 3],4),([11, 2, 1],4),([6, 2, 1, 1, 1, 1, 1, 1],2)])
theorem end14_58_0 : signedWire false 14 (by simp [good]) 2 ([8, 2, 1, 1, 1, 1],0)=([6, 5, 3],2) := by decide +kernel
theorem end14_58_1 : signedWire false 14 (by simp [good]) 2 ([8, 2, 1, 1, 1, 1],1)=([6, 2, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_58_2 : signedWire false 14 (by simp [good]) 2 ([8, 2, 1, 1, 1, 1],2)=([6, 5, 3],4) := by decide +kernel
theorem end14_58_3 : signedWire false 14 (by simp [good]) 2 ([8, 2, 1, 1, 1, 1],3)=([11, 2, 1],4) := by decide +kernel
theorem end14_58_4 : signedWire false 14 (by simp [good]) 2 ([8, 2, 1, 1, 1, 1],4)=([6, 2, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem true14_58 : rowTrue false 14 (by simp [good]) row14_58 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([8, 2, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_58_0,end14_58_1,end14_58_2,end14_58_3,end14_58_4,row14_58]
def row14_59 : Row := (2,[7, 4, 1, 1, 1],[([5, 2, 2, 2, 1, 1, 1],1),([5, 4, 1, 1, 1, 1, 1],3),([9, 1, 1, 1, 1, 1],1),([10, 4],4),([5, 4, 1, 1, 1, 1, 1],4)])
theorem end14_59_0 : signedWire false 14 (by simp [good]) 2 ([7, 4, 1, 1, 1],0)=([5, 2, 2, 2, 1, 1, 1],1) := by decide +kernel
theorem end14_59_1 : signedWire false 14 (by simp [good]) 2 ([7, 4, 1, 1, 1],1)=([5, 4, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_59_2 : signedWire false 14 (by simp [good]) 2 ([7, 4, 1, 1, 1],2)=([9, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_59_3 : signedWire false 14 (by simp [good]) 2 ([7, 4, 1, 1, 1],3)=([10, 4],4) := by decide +kernel
theorem end14_59_4 : signedWire false 14 (by simp [good]) 2 ([7, 4, 1, 1, 1],4)=([5, 4, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_59 : rowTrue false 14 (by simp [good]) row14_59 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 2 ([7, 4, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_59_0,end14_59_1,end14_59_2,end14_59_3,end14_59_4,row14_59]
#print axioms true14_59
end Logged
