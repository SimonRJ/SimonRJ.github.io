import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_15 : Row := (0,[5, 3, 3, 2, 1],[([6, 2, 2, 2, 2],0),([3, 3, 3, 2, 1, 1, 1],3),([5, 2, 1, 1, 1, 1, 1, 1, 1],1),([3, 3, 2, 2, 2, 1, 1],0),([6, 5, 1, 1, 1],2)])
theorem end14_15_0 : signedWire false 14 (by simp [good]) 0 ([5, 3, 3, 2, 1],0)=([6, 2, 2, 2, 2],0) := by decide +kernel
theorem end14_15_1 : signedWire false 14 (by simp [good]) 0 ([5, 3, 3, 2, 1],1)=([3, 3, 3, 2, 1, 1, 1],3) := by decide +kernel
theorem end14_15_2 : signedWire false 14 (by simp [good]) 0 ([5, 3, 3, 2, 1],2)=([5, 2, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_15_3 : signedWire false 14 (by simp [good]) 0 ([5, 3, 3, 2, 1],3)=([3, 3, 2, 2, 2, 1, 1],0) := by decide +kernel
theorem end14_15_4 : signedWire false 14 (by simp [good]) 0 ([5, 3, 3, 2, 1],4)=([6, 5, 1, 1, 1],2) := by decide +kernel
theorem true14_15 : rowTrue false 14 (by simp [good]) row14_15 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([5, 3, 3, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_15_0,end14_15_1,end14_15_2,end14_15_3,end14_15_4,row14_15]
def row14_16 : Row := (0,[5, 3, 2, 2, 2],[([5, 5, 2, 2],1),([3, 3, 2, 2, 2, 1, 1],3),([5, 5, 3, 1],0),([8, 1, 1, 1, 1, 1, 1],0),([6, 3, 3, 1, 1],1)])
theorem end14_16_0 : signedWire false 14 (by simp [good]) 0 ([5, 3, 2, 2, 2],0)=([5, 5, 2, 2],1) := by decide +kernel
theorem end14_16_1 : signedWire false 14 (by simp [good]) 0 ([5, 3, 2, 2, 2],1)=([3, 3, 2, 2, 2, 1, 1],3) := by decide +kernel
theorem end14_16_2 : signedWire false 14 (by simp [good]) 0 ([5, 3, 2, 2, 2],2)=([5, 5, 3, 1],0) := by decide +kernel
theorem end14_16_3 : signedWire false 14 (by simp [good]) 0 ([5, 3, 2, 2, 2],3)=([8, 1, 1, 1, 1, 1, 1],0) := by decide +kernel
theorem end14_16_4 : signedWire false 14 (by simp [good]) 0 ([5, 3, 2, 2, 2],4)=([6, 3, 3, 1, 1],1) := by decide +kernel
theorem true14_16 : rowTrue false 14 (by simp [good]) row14_16 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([5, 3, 2, 2, 2],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_16_0,end14_16_1,end14_16_2,end14_16_3,end14_16_4,row14_16]
def row14_17 : Row := (0,[5, 1, 1, 1, 1, 1, 1, 1, 1, 1],[([8, 1, 1, 1, 1, 1, 1],2),([6, 2, 2, 2, 2],3),([13, 1],1),([6, 3, 2, 2, 1],2),([5, 2, 1, 1, 1, 1, 1, 1, 1],2)])
theorem end14_17_0 : signedWire false 14 (by simp [good]) 0 ([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],0)=([8, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_17_1 : signedWire false 14 (by simp [good]) 0 ([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],1)=([6, 2, 2, 2, 2],3) := by decide +kernel
theorem end14_17_2 : signedWire false 14 (by simp [good]) 0 ([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],2)=([13, 1],1) := by decide +kernel
theorem end14_17_3 : signedWire false 14 (by simp [good]) 0 ([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],3)=([6, 3, 2, 2, 1],2) := by decide +kernel
theorem end14_17_4 : signedWire false 14 (by simp [good]) 0 ([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],4)=([5, 2, 1, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem true14_17 : rowTrue false 14 (by simp [good]) row14_17 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([5, 1, 1, 1, 1, 1, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_17_0,end14_17_1,end14_17_2,end14_17_3,end14_17_4,row14_17]
#print axioms true14_17
end Logged
