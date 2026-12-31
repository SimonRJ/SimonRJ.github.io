import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_111 : Row := (4,[8, 4, 1, 1],[([7, 7],3),([6, 4, 1, 1, 1, 1],3),([7, 7],2),([3, 2, 2, 2, 2, 1, 1, 1],1),([7, 2, 1, 1, 1, 1, 1],1)])
theorem end14_111_0 : signedWire false 14 (by simp [good]) 4 ([8, 4, 1, 1],0)=([7, 7],3) := by decide +kernel
theorem end14_111_1 : signedWire false 14 (by simp [good]) 4 ([8, 4, 1, 1],1)=([6, 4, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_111_2 : signedWire false 14 (by simp [good]) 4 ([8, 4, 1, 1],2)=([7, 7],2) := by decide +kernel
theorem end14_111_3 : signedWire false 14 (by simp [good]) 4 ([8, 4, 1, 1],3)=([3, 2, 2, 2, 2, 1, 1, 1],1) := by decide +kernel
theorem end14_111_4 : signedWire false 14 (by simp [good]) 4 ([8, 4, 1, 1],4)=([7, 2, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_111 : rowTrue false 14 (by simp [good]) row14_111 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([8, 4, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_111_0,end14_111_1,end14_111_2,end14_111_3,end14_111_4,row14_111]
def row14_112 : Row := (4,[8, 3, 2, 1],[([3, 3, 3, 1, 1, 1, 1, 1],2),([6, 3, 2, 1, 1, 1],3),([4, 2, 2, 1, 1, 1, 1, 1, 1],0),([5, 3, 2, 2, 2],1),([6, 4, 1, 1, 1, 1],0)])
theorem end14_112_0 : signedWire false 14 (by simp [good]) 4 ([8, 3, 2, 1],0)=([3, 3, 3, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_112_1 : signedWire false 14 (by simp [good]) 4 ([8, 3, 2, 1],1)=([6, 3, 2, 1, 1, 1],3) := by decide +kernel
theorem end14_112_2 : signedWire false 14 (by simp [good]) 4 ([8, 3, 2, 1],2)=([4, 2, 2, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_112_3 : signedWire false 14 (by simp [good]) 4 ([8, 3, 2, 1],3)=([5, 3, 2, 2, 2],1) := by decide +kernel
theorem end14_112_4 : signedWire false 14 (by simp [good]) 4 ([8, 3, 2, 1],4)=([6, 4, 1, 1, 1, 1],0) := by decide +kernel
theorem true14_112 : rowTrue false 14 (by simp [good]) row14_112 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([8, 3, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_112_0,end14_112_1,end14_112_2,end14_112_3,end14_112_4,row14_112]
def row14_113 : Row := (4,[8, 2, 2, 2],[([8, 3, 3],2),([6, 2, 2, 2, 1, 1],3),([9, 3, 1, 1],0),([5, 5, 2, 1, 1],4),([6, 2, 2, 2, 1, 1],4)])
theorem end14_113_0 : signedWire false 14 (by simp [good]) 4 ([8, 2, 2, 2],0)=([8, 3, 3],2) := by decide +kernel
theorem end14_113_1 : signedWire false 14 (by simp [good]) 4 ([8, 2, 2, 2],1)=([6, 2, 2, 2, 1, 1],3) := by decide +kernel
theorem end14_113_2 : signedWire false 14 (by simp [good]) 4 ([8, 2, 2, 2],2)=([9, 3, 1, 1],0) := by decide +kernel
theorem end14_113_3 : signedWire false 14 (by simp [good]) 4 ([8, 2, 2, 2],3)=([5, 5, 2, 1, 1],4) := by decide +kernel
theorem end14_113_4 : signedWire false 14 (by simp [good]) 4 ([8, 2, 2, 2],4)=([6, 2, 2, 2, 1, 1],4) := by decide +kernel
theorem true14_113 : rowTrue false 14 (by simp [good]) row14_113 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([8, 2, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_113_0,end14_113_1,end14_113_2,end14_113_3,end14_113_4,row14_113]
#print axioms true14_113
end Logged
