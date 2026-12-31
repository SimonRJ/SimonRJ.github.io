import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_30 : Row := (1,[9, 3, 2],[([10, 2, 2],2),([6, 4, 2, 2],3),([4, 3, 2, 2, 1, 1, 1],1),([6, 3, 3, 2],0),([6, 6, 1, 1],2)])
theorem end14_30_0 : signedWire false 14 (by simp [good]) 1 ([9, 3, 2],0)=([10, 2, 2],2) := by decide +kernel
theorem end14_30_1 : signedWire false 14 (by simp [good]) 1 ([9, 3, 2],1)=([6, 4, 2, 2],3) := by decide +kernel
theorem end14_30_2 : signedWire false 14 (by simp [good]) 1 ([9, 3, 2],2)=([4, 3, 2, 2, 1, 1, 1],1) := by decide +kernel
theorem end14_30_3 : signedWire false 14 (by simp [good]) 1 ([9, 3, 2],3)=([6, 3, 3, 2],0) := by decide +kernel
theorem end14_30_4 : signedWire false 14 (by simp [good]) 1 ([9, 3, 2],4)=([6, 6, 1, 1],2) := by decide +kernel
theorem true14_30 : rowTrue false 14 (by simp [good]) row14_30 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([9, 3, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_30_0,end14_30_1,end14_30_2,end14_30_3,end14_30_4,row14_30]
def row14_31 : Row := (1,[8, 6],[([9, 5],2),([4, 3, 2, 2, 1, 1, 1],2),([9, 5],4),([4, 3, 2, 2, 1, 1, 1],4),([7, 4, 1, 1, 1],1)])
theorem end14_31_0 : signedWire false 14 (by simp [good]) 1 ([8, 6],0)=([9, 5],2) := by decide +kernel
theorem end14_31_1 : signedWire false 14 (by simp [good]) 1 ([8, 6],1)=([4, 3, 2, 2, 1, 1, 1],2) := by decide +kernel
theorem end14_31_2 : signedWire false 14 (by simp [good]) 1 ([8, 6],2)=([9, 5],4) := by decide +kernel
theorem end14_31_3 : signedWire false 14 (by simp [good]) 1 ([8, 6],3)=([4, 3, 2, 2, 1, 1, 1],4) := by decide +kernel
theorem end14_31_4 : signedWire false 14 (by simp [good]) 1 ([8, 6],4)=([7, 4, 1, 1, 1],1) := by decide +kernel
theorem true14_31 : rowTrue false 14 (by simp [good]) row14_31 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([8, 6],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_31_0,end14_31_1,end14_31_2,end14_31_3,end14_31_4,row14_31]
def row14_32 : Row := (1,[8, 1, 1, 1, 1, 1, 1],[([9, 5],1),([6, 1, 1, 1, 1, 1, 1, 1, 1],3),([6, 4, 2, 2],0),([11, 1, 1, 1],4),([6, 6, 1, 1],1)])
theorem end14_32_0 : signedWire false 14 (by simp [good]) 1 ([8, 1, 1, 1, 1, 1, 1],0)=([9, 5],1) := by decide +kernel
theorem end14_32_1 : signedWire false 14 (by simp [good]) 1 ([8, 1, 1, 1, 1, 1, 1],1)=([6, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_32_2 : signedWire false 14 (by simp [good]) 1 ([8, 1, 1, 1, 1, 1, 1],2)=([6, 4, 2, 2],0) := by decide +kernel
theorem end14_32_3 : signedWire false 14 (by simp [good]) 1 ([8, 1, 1, 1, 1, 1, 1],3)=([11, 1, 1, 1],4) := by decide +kernel
theorem end14_32_4 : signedWire false 14 (by simp [good]) 1 ([8, 1, 1, 1, 1, 1, 1],4)=([6, 6, 1, 1],1) := by decide +kernel
theorem true14_32 : rowTrue false 14 (by simp [good]) row14_32 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([8, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_32_0,end14_32_1,end14_32_2,end14_32_3,end14_32_4,row14_32]
#print axioms true14_32
end Logged
