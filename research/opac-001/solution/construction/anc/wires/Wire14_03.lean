import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_9 : Row := (0,[6, 4, 1, 1, 1, 1],[([5, 5, 2, 2],0),([4, 4, 1, 1, 1, 1, 1, 1],3),([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],1),([9, 4, 1],4),([6, 2, 2, 2, 2],1)])
theorem end14_9_0 : signedWire false 14 (by simp [good]) 0 ([6, 4, 1, 1, 1, 1],0)=([5, 5, 2, 2],0) := by decide +kernel
theorem end14_9_1 : signedWire false 14 (by simp [good]) 0 ([6, 4, 1, 1, 1, 1],1)=([4, 4, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_9_2 : signedWire false 14 (by simp [good]) 0 ([6, 4, 1, 1, 1, 1],2)=([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_9_3 : signedWire false 14 (by simp [good]) 0 ([6, 4, 1, 1, 1, 1],3)=([9, 4, 1],4) := by decide +kernel
theorem end14_9_4 : signedWire false 14 (by simp [good]) 0 ([6, 4, 1, 1, 1, 1],4)=([6, 2, 2, 2, 2],1) := by decide +kernel
theorem true14_9 : rowTrue false 14 (by simp [good]) row14_9 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([6, 4, 1, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_9_0,end14_9_1,end14_9_2,end14_9_3,end14_9_4,row14_9]
def row14_10 : Row := (0,[6, 3, 2, 1, 1, 1],[([8, 6],1),([4, 3, 2, 1, 1, 1, 1, 1],3),([6, 3, 2, 2, 1],1),([9, 3, 2],4),([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3)])
theorem end14_10_0 : signedWire false 14 (by simp [good]) 0 ([6, 3, 2, 1, 1, 1],0)=([8, 6],1) := by decide +kernel
theorem end14_10_1 : signedWire false 14 (by simp [good]) 0 ([6, 3, 2, 1, 1, 1],1)=([4, 3, 2, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_10_2 : signedWire false 14 (by simp [good]) 0 ([6, 3, 2, 1, 1, 1],2)=([6, 3, 2, 2, 1],1) := by decide +kernel
theorem end14_10_3 : signedWire false 14 (by simp [good]) 0 ([6, 3, 2, 1, 1, 1],3)=([9, 3, 2],4) := by decide +kernel
theorem end14_10_4 : signedWire false 14 (by simp [good]) 0 ([6, 3, 2, 1, 1, 1],4)=([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],3) := by decide +kernel
theorem true14_10 : rowTrue false 14 (by simp [good]) row14_10 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([6, 3, 2, 1, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_10_0,end14_10_1,end14_10_2,end14_10_3,end14_10_4,row14_10]
def row14_11 : Row := (0,[6, 2, 2, 2, 1, 1],[([5, 4, 3, 2],3),([4, 2, 2, 2, 1, 1, 1, 1],3),([6, 3, 2, 2, 1],4),([6, 4, 2, 1, 1],4),([5, 5, 2, 2],2)])
theorem end14_11_0 : signedWire false 14 (by simp [good]) 0 ([6, 2, 2, 2, 1, 1],0)=([5, 4, 3, 2],3) := by decide +kernel
theorem end14_11_1 : signedWire false 14 (by simp [good]) 0 ([6, 2, 2, 2, 1, 1],1)=([4, 2, 2, 2, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_11_2 : signedWire false 14 (by simp [good]) 0 ([6, 2, 2, 2, 1, 1],2)=([6, 3, 2, 2, 1],4) := by decide +kernel
theorem end14_11_3 : signedWire false 14 (by simp [good]) 0 ([6, 2, 2, 2, 1, 1],3)=([6, 4, 2, 1, 1],4) := by decide +kernel
theorem end14_11_4 : signedWire false 14 (by simp [good]) 0 ([6, 2, 2, 2, 1, 1],4)=([5, 5, 2, 2],2) := by decide +kernel
theorem true14_11 : rowTrue false 14 (by simp [good]) row14_11 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 0 ([6, 2, 2, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_11_0,end14_11_1,end14_11_2,end14_11_3,end14_11_4,row14_11]
#print axioms true14_11
end Logged
