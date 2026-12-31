import WireIndex
namespace Logged
open OPAC OPAC.Port OPAC.Port.Direct
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def row14_36 : Row := (1,[6, 4, 2, 1, 1],[([9, 5],0),([4, 4, 2, 1, 1, 1, 1],3),([11, 1, 1, 1],1),([5, 3, 1, 1, 1, 1, 1, 1],1),([6, 4, 3, 1],0)])
theorem end14_36_0 : signedWire false 14 (by simp [good]) 1 ([6, 4, 2, 1, 1],0)=([9, 5],0) := by decide +kernel
theorem end14_36_1 : signedWire false 14 (by simp [good]) 1 ([6, 4, 2, 1, 1],1)=([4, 4, 2, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_36_2 : signedWire false 14 (by simp [good]) 1 ([6, 4, 2, 1, 1],2)=([11, 1, 1, 1],1) := by decide +kernel
theorem end14_36_3 : signedWire false 14 (by simp [good]) 1 ([6, 4, 2, 1, 1],3)=([5, 3, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem end14_36_4 : signedWire false 14 (by simp [good]) 1 ([6, 4, 2, 1, 1],4)=([6, 4, 3, 1],0) := by decide +kernel
theorem true14_36 : rowTrue false 14 (by simp [good]) row14_36 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([6, 4, 2, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_36_0,end14_36_1,end14_36_2,end14_36_3,end14_36_4,row14_36]
def row14_37 : Row := (1,[6, 3, 3, 1, 1],[([3, 3, 3, 3, 1, 1],1),([4, 3, 3, 1, 1, 1, 1],3),([6, 3, 3, 2],1),([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],2),([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],1)])
theorem end14_37_0 : signedWire false 14 (by simp [good]) 1 ([6, 3, 3, 1, 1],0)=([3, 3, 3, 3, 1, 1],1) := by decide +kernel
theorem end14_37_1 : signedWire false 14 (by simp [good]) 1 ([6, 3, 3, 1, 1],1)=([4, 3, 3, 1, 1, 1, 1],3) := by decide +kernel
theorem end14_37_2 : signedWire false 14 (by simp [good]) 1 ([6, 3, 3, 1, 1],2)=([6, 3, 3, 2],1) := by decide +kernel
theorem end14_37_3 : signedWire false 14 (by simp [good]) 1 ([6, 3, 3, 1, 1],3)=([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],2) := by decide +kernel
theorem end14_37_4 : signedWire false 14 (by simp [good]) 1 ([6, 3, 3, 1, 1],4)=([2, 2, 2, 2, 1, 1, 1, 1, 1, 1],1) := by decide +kernel
theorem true14_37 : rowTrue false 14 (by simp [good]) row14_37 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([6, 3, 3, 1, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_37_0,end14_37_1,end14_37_2,end14_37_3,end14_37_4,row14_37]
def row14_38 : Row := (1,[6, 3, 2, 2, 1],[([10, 2, 2],1),([4, 3, 2, 2, 1, 1, 1],3),([7, 3, 2, 1, 1],0),([6, 5, 2, 1],2),([6, 6, 1, 1],4)])
theorem end14_38_0 : signedWire false 14 (by simp [good]) 1 ([6, 3, 2, 2, 1],0)=([10, 2, 2],1) := by decide +kernel
theorem end14_38_1 : signedWire false 14 (by simp [good]) 1 ([6, 3, 2, 2, 1],1)=([4, 3, 2, 2, 1, 1, 1],3) := by decide +kernel
theorem end14_38_2 : signedWire false 14 (by simp [good]) 1 ([6, 3, 2, 2, 1],2)=([7, 3, 2, 1, 1],0) := by decide +kernel
theorem end14_38_3 : signedWire false 14 (by simp [good]) 1 ([6, 3, 2, 2, 1],3)=([6, 5, 2, 1],2) := by decide +kernel
theorem end14_38_4 : signedWire false 14 (by simp [good]) 1 ([6, 3, 2, 2, 1],4)=([6, 6, 1, 1],4) := by decide +kernel
theorem true14_38 : rowTrue false 14 (by simp [good]) row14_38 := by
  change (List.range 5).map (fun i => signedWire false 14 (by simp [good]) 1 ([6, 3, 2, 2, 1],i))=_
  rw [show List.range 5=[0,1,2,3,4] from rfl]
  simp only [List.map_cons,List.map_nil,end14_38_0,end14_38_1,end14_38_2,end14_38_3,end14_38_4,row14_38]
#print axioms true14_38
end Logged
