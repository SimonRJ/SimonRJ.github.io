import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_24 : Row := (0,[3, 2, 2, 2, 2, 1, 1, 1],[([3, 2, 2, 2, 2, 2, 1],2),([6, 3, 2, 2, 1],3),([3, 2, 2, 2, 2, 2, 1],4),([6, 5, 1, 1, 1],4),([6, 3, 3, 1, 1],4)])
theorem end14_24_0 : signedWire false 14 (by simp [good]) 0 ([3, 2, 2, 2, 2, 1, 1, 1],0)=([3, 2, 2, 2, 2, 2, 1],2) := by decide +kernel
theorem end14_24_1 : signedWire false 14 (by simp [good]) 0 ([3, 2, 2, 2, 2, 1, 1, 1],1)=([6, 3, 2, 2, 1],3) := by decide +kernel
theorem end14_24_2 : signedWire false 14 (by simp [good]) 0 ([3, 2, 2, 2, 2, 1, 1, 1],2)=([3, 2, 2, 2, 2, 2, 1],4) := by decide +kernel
theorem end14_24_3 : signedWire false 14 (by simp [good]) 0 ([3, 2, 2, 2, 2, 1, 1, 1],3)=([6, 5, 1, 1, 1],4) := by decide +kernel
theorem end14_24_4 : signedWire false 14 (by simp [good]) 0 ([3, 2, 2, 2, 2, 1, 1, 1],4)=([6, 3, 3, 1, 1],4) := by decide +kernel
theorem true14_24 : rowTrue false 14 (by simp [good]) row14_24 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([3, 2, 2, 2, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_24_0,end14_24_1,end14_24_2,end14_24_3,end14_24_4,row14_24]
def row14_25 : Row := (0,[2, 2, 2, 2, 2, 2, 2],[([5, 5, 3, 1],1),([5, 5, 3, 1],3),([8, 1, 1, 1, 1, 1, 1],1),([6, 4, 2, 1, 1],0),([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)])
theorem end14_25_0 : signedWire false 14 (by simp [good]) 0 ([2, 2, 2, 2, 2, 2, 2],0)=([5, 5, 3, 1],1) := by decide +kernel
theorem end14_25_1 : signedWire false 14 (by simp [good]) 0 ([2, 2, 2, 2, 2, 2, 2],1)=([5, 5, 3, 1],3) := by decide +kernel
theorem end14_25_2 : signedWire false 14 (by simp [good]) 0 ([2, 2, 2, 2, 2, 2, 2],2)=([8, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_25_3 : signedWire false 14 (by simp [good]) 0 ([2, 2, 2, 2, 2, 2, 2],3)=([6, 4, 2, 1, 1],0) := by decide +kernel
theorem end14_25_4 : signedWire false 14 (by simp [good]) 0 ([2, 2, 2, 2, 2, 2, 2],4)=([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem true14_25 : rowTrue false 14 (by simp [good]) row14_25 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([2, 2, 2, 2, 2, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_25_0,end14_25_1,end14_25_2,end14_25_3,end14_25_4,row14_25]
def row14_26 : Row := (0,[2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],[([9, 4, 1],2),([3, 2, 2, 2, 2, 2, 1],3),([7, 3, 1, 1, 1, 1],0),([6, 5, 1, 1, 1],0),([3, 3, 2, 2, 2, 1, 1],1)])
theorem end14_26_0 : signedWire false 14 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],0)=([9, 4, 1],2) := by decide +kernel
theorem end14_26_1 : signedWire false 14 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],1)=([3, 2, 2, 2, 2, 2, 1],3) := by decide +kernel
theorem end14_26_2 : signedWire false 14 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)=([7, 3, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_26_3 : signedWire false 14 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3)=([6, 5, 1, 1, 1],0) := by decide +kernel
theorem end14_26_4 : signedWire false 14 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],4)=([3, 3, 2, 2, 2, 1, 1],1) := by decide +kernel
theorem true14_26 : rowTrue false 14 (by simp [good]) row14_26 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_26_0,end14_26_1,end14_26_2,end14_26_3,end14_26_4,row14_26]
#print axioms true14_26
end Logged
