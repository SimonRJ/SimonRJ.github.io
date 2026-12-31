import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_3 : Row := (0,[9, 2, 2, 1],[([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0),([7, 2, 2, 1, 1, 1],3),([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],0),([4, 3, 2, 1, 1, 1, 1, 1],1),([8, 1, 1, 1, 1, 1, 1],4)])
theorem end14_3_0 : signedWire false 14 (by simp [good]) 0 ([9, 2, 2, 1],0)=([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_3_1 : signedWire false 14 (by simp [good]) 0 ([9, 2, 2, 1],1)=([7, 2, 2, 1, 1, 1],3) := by decide +kernel
theorem end14_3_2 : signedWire false 14 (by simp [good]) 0 ([9, 2, 2, 1],2)=([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_3_3 : signedWire false 14 (by simp [good]) 0 ([9, 2, 2, 1],3)=([4, 3, 2, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_3_4 : signedWire false 14 (by simp [good]) 0 ([9, 2, 2, 1],4)=([8, 1, 1, 1, 1, 1, 1],4) := by decide +kernel
theorem true14_3 : rowTrue false 14 (by simp [good]) row14_3 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([9, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_3_0,end14_3_1,end14_3_2,end14_3_3,end14_3_4,row14_3]
def row14_4 : Row := (0,[8, 5, 1],[([6, 2, 2, 2, 2],2),([6, 5, 1, 1, 1],3),([6, 2, 2, 2, 2],4),([4, 4, 1, 1, 1, 1, 1, 1],1),([7, 3, 1, 1, 1, 1],1)])
theorem end14_4_0 : signedWire false 14 (by simp [good]) 0 ([8, 5, 1],0)=([6, 2, 2, 2, 2],2) := by decide +kernel
theorem end14_4_1 : signedWire false 14 (by simp [good]) 0 ([8, 5, 1],1)=([6, 5, 1, 1, 1],3) := by decide +kernel
theorem end14_4_2 : signedWire false 14 (by simp [good]) 0 ([8, 5, 1],2)=([6, 2, 2, 2, 2],4) := by decide +kernel
theorem end14_4_3 : signedWire false 14 (by simp [good]) 0 ([8, 5, 1],3)=([4, 4, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_4_4 : signedWire false 14 (by simp [good]) 0 ([8, 5, 1],4)=([7, 3, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_4 : rowTrue false 14 (by simp [good]) row14_4 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([8, 5, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_4_0,end14_4_1,end14_4_2,end14_4_3,end14_4_4,row14_4]
def row14_5 : Row := (0,[8, 4, 2],[([10, 2, 1, 1],3),([6, 4, 2, 1, 1],3),([5, 3, 3, 3],0),([4, 2, 2, 2, 1, 1, 1, 1],1),([7, 2, 2, 1, 1, 1],1)])
theorem end14_5_0 : signedWire false 14 (by simp [good]) 0 ([8, 4, 2],0)=([10, 2, 1, 1],3) := by decide +kernel
theorem end14_5_1 : signedWire false 14 (by simp [good]) 0 ([8, 4, 2],1)=([6, 4, 2, 1, 1],3) := by decide +kernel
theorem end14_5_2 : signedWire false 14 (by simp [good]) 0 ([8, 4, 2],2)=([5, 3, 3, 3],0) := by decide +kernel
theorem end14_5_3 : signedWire false 14 (by simp [good]) 0 ([8, 4, 2],3)=([4, 2, 2, 2, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_5_4 : signedWire false 14 (by simp [good]) 0 ([8, 4, 2],4)=([7, 2, 2, 1, 1, 1],1) := by decide +kernel
theorem true14_5 : rowTrue false 14 (by simp [good]) row14_5 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([8, 4, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_5_0,end14_5_1,end14_5_2,end14_5_3,end14_5_4,row14_5]
#print axioms true14_5
end Logged
