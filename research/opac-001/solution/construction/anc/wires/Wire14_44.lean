import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_132 : Row := (4,[3, 2, 2, 2, 1, 1, 1, 1, 1],[([12, 2],2),([4, 4, 4, 2],3),([3, 3, 3, 1, 1, 1, 1, 1],0),([4, 4, 4, 2],2),([8, 3, 3],0)])
theorem end14_132_0 : signedWire false 14 (by simp [good]) 4 ([3, 2, 2, 2, 1, 1, 1, 1, 1],0)=([12, 2],2) := by decide +kernel
theorem end14_132_1 : signedWire false 14 (by simp [good]) 4 ([3, 2, 2, 2, 1, 1, 1, 1, 1],1)=([4, 4, 4, 2],3) := by decide +kernel
theorem end14_132_2 : signedWire false 14 (by simp [good]) 4 ([3, 2, 2, 2, 1, 1, 1, 1, 1],2)=([3, 3, 3, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_132_3 : signedWire false 14 (by simp [good]) 4 ([3, 2, 2, 2, 1, 1, 1, 1, 1],3)=([4, 4, 4, 2],2) := by decide +kernel
theorem end14_132_4 : signedWire false 14 (by simp [good]) 4 ([3, 2, 2, 2, 1, 1, 1, 1, 1],4)=([8, 3, 3],0) := by decide +kernel
theorem true14_132 : rowTrue false 14 (by simp [good]) row14_132 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([3, 2, 2, 2, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_132_0,end14_132_1,end14_132_2,end14_132_3,end14_132_4,row14_132]
def row14_133 : Row := (4,[2, 2, 2, 2, 2, 2, 1, 1],[([2, 2, 2, 2, 2, 2, 2],2),([5, 3, 3, 2, 1],3),([2, 2, 2, 2, 2, 2, 2],4),([8, 4, 2],0),([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)])
theorem end14_133_0 : signedWire false 14 (by simp [good]) 4 ([2, 2, 2, 2, 2, 2, 1, 1],0)=([2, 2, 2, 2, 2, 2, 2],2) := by decide +kernel
theorem end14_133_1 : signedWire false 14 (by simp [good]) 4 ([2, 2, 2, 2, 2, 2, 1, 1],1)=([5, 3, 3, 2, 1],3) := by decide +kernel
theorem end14_133_2 : signedWire false 14 (by simp [good]) 4 ([2, 2, 2, 2, 2, 2, 1, 1],2)=([2, 2, 2, 2, 2, 2, 2],4) := by decide +kernel
theorem end14_133_3 : signedWire false 14 (by simp [good]) 4 ([2, 2, 2, 2, 2, 2, 1, 1],3)=([8, 4, 2],0) := by decide +kernel
theorem end14_133_4 : signedWire false 14 (by simp [good]) 4 ([2, 2, 2, 2, 2, 2, 1, 1],4)=([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem true14_133 : rowTrue false 14 (by simp [good]) row14_133 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([2, 2, 2, 2, 2, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_133_0,end14_133_1,end14_133_2,end14_133_3,end14_133_4,row14_133]
def row14_134 : Row := (4,[2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],[([9, 2, 2, 1],2),([2, 2, 2, 2, 2, 2, 2],3),([9, 2, 2, 1],0),([2, 2, 2, 2, 2, 2, 2],0),([6, 2, 2, 2, 1, 1],1)])
theorem end14_134_0 : signedWire false 14 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0)=([9, 2, 2, 1],2) := by decide +kernel
theorem end14_134_1 : signedWire false 14 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1)=([2, 2, 2, 2, 2, 2, 2],3) := by decide +kernel
theorem end14_134_2 : signedWire false 14 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)=([9, 2, 2, 1],0) := by decide +kernel
theorem end14_134_3 : signedWire false 14 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3)=([2, 2, 2, 2, 2, 2, 2],0) := by decide +kernel
theorem end14_134_4 : signedWire false 14 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4)=([6, 2, 2, 2, 1, 1],1) := by decide +kernel
theorem true14_134 : rowTrue false 14 (by simp [good]) row14_134 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_134_0,end14_134_1,end14_134_2,end14_134_3,end14_134_4,row14_134]
#print axioms true14_134
end Logged
