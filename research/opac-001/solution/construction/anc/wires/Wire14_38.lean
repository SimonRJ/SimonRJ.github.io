import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_114 : Row := (4,[7, 6, 1],[([8, 5, 1],2),([12, 2],3),([8, 5, 1],4),([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],0),([6, 4, 1, 1, 1, 1],1)])
theorem end14_114_0 : signedWire false 14 (by simp [good]) 4 ([7, 6, 1],0)=([8, 5, 1],2) := by decide +kernel
theorem end14_114_1 : signedWire false 14 (by simp [good]) 4 ([7, 6, 1],1)=([12, 2],3) := by decide +kernel
theorem end14_114_2 : signedWire false 14 (by simp [good]) 4 ([7, 6, 1],2)=([8, 5, 1],4) := by decide +kernel
theorem end14_114_3 : signedWire false 14 (by simp [good]) 4 ([7, 6, 1],3)=([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_114_4 : signedWire false 14 (by simp [good]) 4 ([7, 6, 1],4)=([6, 4, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_114 : rowTrue false 14 (by simp [good]) row14_114 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([7, 6, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_114_0,end14_114_1,end14_114_2,end14_114_3,end14_114_4,row14_114]
def row14_115 : Row := (4,[7, 5, 2],[([8, 4, 2],2),([5, 5, 2, 1, 1],3),([8, 4, 2],4),([8, 3, 3],3),([6, 3, 2, 1, 1, 1],1)])
theorem end14_115_0 : signedWire false 14 (by simp [good]) 4 ([7, 5, 2],0)=([8, 4, 2],2) := by decide +kernel
theorem end14_115_1 : signedWire false 14 (by simp [good]) 4 ([7, 5, 2],1)=([5, 5, 2, 1, 1],3) := by decide +kernel
theorem end14_115_2 : signedWire false 14 (by simp [good]) 4 ([7, 5, 2],2)=([8, 4, 2],4) := by decide +kernel
theorem end14_115_3 : signedWire false 14 (by simp [good]) 4 ([7, 5, 2],3)=([8, 3, 3],3) := by decide +kernel
theorem end14_115_4 : signedWire false 14 (by simp [good]) 4 ([7, 5, 2],4)=([6, 3, 2, 1, 1, 1],1) := by decide +kernel
theorem true14_115 : rowTrue false 14 (by simp [good]) row14_115 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([7, 5, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_115_0,end14_115_1,end14_115_2,end14_115_3,end14_115_4,row14_115]
def row14_116 : Row := (4,[7, 4, 3],[([6, 3, 2, 1, 1, 1],2),([5, 4, 3, 1, 1],3),([6, 3, 2, 1, 1, 1],4),([4, 4, 3, 3],2),([12, 2],4)])
theorem end14_116_0 : signedWire false 14 (by simp [good]) 4 ([7, 4, 3],0)=([6, 3, 2, 1, 1, 1],2) := by decide +kernel
theorem end14_116_1 : signedWire false 14 (by simp [good]) 4 ([7, 4, 3],1)=([5, 4, 3, 1, 1],3) := by decide +kernel
theorem end14_116_2 : signedWire false 14 (by simp [good]) 4 ([7, 4, 3],2)=([6, 3, 2, 1, 1, 1],4) := by decide +kernel
theorem end14_116_3 : signedWire false 14 (by simp [good]) 4 ([7, 4, 3],3)=([4, 4, 3, 3],2) := by decide +kernel
theorem end14_116_4 : signedWire false 14 (by simp [good]) 4 ([7, 4, 3],4)=([12, 2],4) := by decide +kernel
theorem true14_116 : rowTrue false 14 (by simp [good]) row14_116 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 4 ([7, 4, 3],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_116_0,end14_116_1,end14_116_2,end14_116_3,end14_116_4,row14_116]
#print axioms true14_116
end Logged
