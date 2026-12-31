import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_87 : Row := (3,[7, 5, 1, 1],[([8, 4, 1, 1],2),([5, 5, 1, 1, 1, 1],3),([8, 4, 1, 1],4),([4, 4, 4, 1, 1],0),([7, 6, 1],1)])
theorem end14_87_0 : signedWire false 14 (by simp [good]) 3 ([7, 5, 1, 1],0)=([8, 4, 1, 1],2) := by decide +kernel
theorem end14_87_1 : signedWire false 14 (by simp [good]) 3 ([7, 5, 1, 1],1)=([5, 5, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_87_2 : signedWire false 14 (by simp [good]) 3 ([7, 5, 1, 1],2)=([8, 4, 1, 1],4) := by decide +kernel
theorem end14_87_3 : signedWire false 14 (by simp [good]) 3 ([7, 5, 1, 1],3)=([4, 4, 4, 1, 1],0) := by decide +kernel
theorem end14_87_4 : signedWire false 14 (by simp [good]) 3 ([7, 5, 1, 1],4)=([7, 6, 1],1) := by decide +kernel
theorem true14_87 : rowTrue false 14 (by simp [good]) row14_87 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([7, 5, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_87_0,end14_87_1,end14_87_2,end14_87_3,end14_87_4,row14_87]
def row14_88 : Row := (3,[7, 4, 2, 1],[([5, 3, 2, 2, 1, 1],4),([5, 4, 2, 1, 1, 1],3),([3, 2, 2, 2, 1, 1, 1, 1, 1],1),([5, 4, 2, 1, 1, 1],2),([9, 2, 1, 1, 1],3)])
theorem end14_88_0 : signedWire false 14 (by simp [good]) 3 ([7, 4, 2, 1],0)=([5, 3, 2, 2, 1, 1],4) := by decide +kernel
theorem end14_88_1 : signedWire false 14 (by simp [good]) 3 ([7, 4, 2, 1],1)=([5, 4, 2, 1, 1, 1],3) := by decide +kernel
theorem end14_88_2 : signedWire false 14 (by simp [good]) 3 ([7, 4, 2, 1],2)=([3, 2, 2, 2, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_88_3 : signedWire false 14 (by simp [good]) 3 ([7, 4, 2, 1],3)=([5, 4, 2, 1, 1, 1],2) := by decide +kernel
theorem end14_88_4 : signedWire false 14 (by simp [good]) 3 ([7, 4, 2, 1],4)=([9, 2, 1, 1, 1],3) := by decide +kernel
theorem true14_88 : rowTrue false 14 (by simp [good]) row14_88 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([7, 4, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_88_0,end14_88_1,end14_88_2,end14_88_3,end14_88_4,row14_88]
def row14_89 : Row := (3,[7, 3, 3, 1],[([7, 6, 1],0),([5, 3, 3, 1, 1, 1],3),([4, 4, 3, 2, 1],0),([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],1),([5, 3, 2, 2, 1, 1],2)])
theorem end14_89_0 : signedWire false 14 (by simp [good]) 3 ([7, 3, 3, 1],0)=([7, 6, 1],0) := by decide +kernel
theorem end14_89_1 : signedWire false 14 (by simp [good]) 3 ([7, 3, 3, 1],1)=([5, 3, 3, 1, 1, 1],3) := by decide +kernel
theorem end14_89_2 : signedWire false 14 (by simp [good]) 3 ([7, 3, 3, 1],2)=([4, 4, 3, 2, 1],0) := by decide +kernel
theorem end14_89_3 : signedWire false 14 (by simp [good]) 3 ([7, 3, 3, 1],3)=([4, 2, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_89_4 : signedWire false 14 (by simp [good]) 3 ([7, 3, 3, 1],4)=([5, 3, 2, 2, 1, 1],2) := by decide +kernel
theorem true14_89 : rowTrue false 14 (by simp [good]) row14_89 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 3 ([7, 3, 3, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_89_0,end14_89_1,end14_89_2,end14_89_3,end14_89_4,row14_89]
#print axioms true14_89
end Logged
